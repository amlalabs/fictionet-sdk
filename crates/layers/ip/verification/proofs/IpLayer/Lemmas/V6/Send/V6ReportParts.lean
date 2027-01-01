import IpLayer.Lemmas.ReportRoomPost
import IpLayer.Effect.Host.Room
import IpLayer.Top.Routed.Config
import IpLayer.Lemmas.V6.Send.V6SendSpec3

/-! # The parts of `v6.report`

`reportFrom6` is the call once the source of the message is chosen, `reportPlaced6` once the message has a place.
`Told6From` and `Reported6` say what the call leaves: a message, or the reason why there is none. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4 IpLayerFrontFitting Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- The limit on the rate of errors, the quote of `[inv0, inv1, inv2]`, and the message from `from_`. -/
def reportPlaced6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (inv0 inv1 inv2 : Slice U8)
    (error : fictionet_proto_ip.icmp.Message) (source from_ : U128) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := do
  let (allowed, limit) ← icmp.Limit.take host.limit now
  if allowed then do
    let i ← v6.MTU_MIN - v6.HEADER
    let room ← i - 8#usize
    let first ← v6.cut inv0 room
    let s1 ← Array.index_usize (Array.make 3#usize [inv0, inv1, inv2]) 1#usize
    let i1 := Slice.len first
    let i2 ← room - i1
    let second ← v6.cut s1 i2
    let s2 ← Array.index_usize (Array.make 3#usize [inv0, inv1, inv2]) 2#usize
    let i3 := Slice.len first
    let i4 ← room - i3
    let i5 := Slice.len second
    let i6 ← i4 - i5
    let third ← v6.cut s2 i6
    v6.send mem { host with limit } (source, from_) error (Array.make 3#usize [first, second, third])
  else ok { host with limit }

/-- A Time Exceeded has its place already; any other report makes sure of one first. -/
def reportFrom6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (now : U64) (inv0 inv1 inv2 : Slice U8) (rep : v6.Report6) (source from_ : U128) :
    Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := do
  let hop ← Host.next_hop6 mem host source
  if core.option.Option.is_none hop then ok host
  else if rep.timeout then reportPlaced6 mem now inv0 inv1 inv2 rep.error source from_ host
  else do
    let (placed, settled) ← Host.room_for_answer mem host now
    if placed then reportPlaced6 mem now inv0 inv1 inv2 rep.error source from_ settled else ok settled

/-- The frame `f` is the ICMPv6 message `error` with the start of the packet `quoted`. -/
def ErrorFrame6 (cfg : HostConfig) (error : fictionet_proto_ip.icmp.Message) (quoted : Bytes)
    (f : StackBoundary.Frame) : Prop :=
  ∃ pk x,
    (match error with
     | .V6DestinationUnreachable code => x = .destinationUnreachable code.bv (quoted.take 1232)
     | .V6TimeExceeded code => x = .timeExceeded code.bv (quoted.take 1232)
     | .V6ParameterProblem code ptr => x = .parameterProblem code.bv ptr.bv (quoted.take 1232)
     | _ => False) ∧
    (∀ cfg6 : Ipv6Config, (∀ n, cfg6.recognizesOption n = false) → Ipv6Encodes cfg6 pk f.bytes) ∧
    Ipv6NodeMaySend (nodeAddresses cfg) true pk.header ∧
    pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
    Icmp6Encodes (BitVec.ofNat 128 (v6Src f.bytes)) (BitVec.ofNat 128 (v6Dst f.bytes)) x pk.body

/-- What `reportFrom6` tells the host `source` about a packet to `destination`, or why it tells nothing. -/
def Told6From (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (e6 : Addresses6) (gw : U128) (errors : List Nat) (now : U64) (rep : v6.Report6)
    (quoted : Bytes) (source destination : U128) (host h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Option StackBoundary.Frame → Prop
  | none =>
      (e6.held = [] ∧ h' = host) ∨
      (hop6Of gw e6 source = none ∧ h' = host ∧ ∃ from_, (∃ e ∈ e6.held, e.address = from_) ∧
        ((nodeAddresses cfg).unicastDst destination.bv → from_ = destination)) ∨
      (rep.timeout = false ∧ ring.most.val ≤ ring.len.val ∧ h' = { host with icmp := ring } ∧
        Host.room_for_answer mem host now = ok (false, h')) ∨
      ¬ Icmp6RateLimited 9 1 ((errors ++ [now.val]).map (· / 100))
  | some f =>
      Icmp6RateLimited 9 1 ((errors ++ [now.val]).map (· / 100)) ∧
      f.bytes.length ≤ 1280 ∧ f.bytes.length ≤ cfg.mtu6 ∧ Goes6 (hop6Of gw e6 source) source f ∧
      Icmp6SourceAddress (nodeAddresses cfg) destination.bv (BitVec.ofNat 128 (v6Src f.bytes)) ∧
      ErrorFrame6 cfg rep.error quoted f

/-- What `v6.report` tells the host `source` about the packet `quoted` to `destination`, or why it tells nothing. -/
def Reported6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (e6 : Addresses6) (gw : U128) (errors : List Nat) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (rep : v6.Report6)
    (quoted : Bytes) (source destination : Nat) (host h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Option StackBoundary.Frame → Prop
  | none =>
      source = 0 ∨ source = 1 ∨ v6IsMulticast source = true ∨
      ((v6IsMulticast destination = true ∨ cast ≠ .Unicast) ∧ rep.group = false) ∨
      (e6.held = [] ∧ h' = host) ∨
      (∃ src_ : U128, src_.val = source ∧ hop6Of gw e6 src_ = none ∧ h' = host ∧
        source ≠ 0 ∧ source ≠ 1 ∧ v6IsMulticast source = false ∧
        ((v6IsMulticast destination = false ∧ cast = .Unicast) ∨ rep.group = true) ∧
        ∃ from_, (∃ e ∈ e6.held, e.address = from_) ∧
          ((nodeAddresses cfg).unicastDst (BitVec.ofNat 128 destination) → from_.val = destination)) ∨
      (rep.timeout = false ∧ ring.most.val ≤ ring.len.val ∧ h' = { host with icmp := ring } ∧
        Host.room_for_answer mem host now = ok (false, h')) ∨
      ¬ Icmp6RateLimited 9 1 ((errors ++ [now.val]).map (· / 100))
  | some f =>
      source ≠ 0 ∧ source ≠ 1 ∧ v6IsMulticast source = false ∧
      ((v6IsMulticast destination = false ∧ cast = .Unicast) ∨ rep.group = true) ∧
      Icmp6RateLimited 9 1 ((errors ++ [now.val]).map (· / 100)) ∧
      f.bytes.length ≤ 1280 ∧ f.bytes.length ≤ cfg.mtu6 ∧ (∃ src_ : U128, src_.val = source ∧ Goes6 (hop6Of gw e6 src_) src_ f) ∧
      Icmp6SourceAddress (nodeAddresses cfg) (BitVec.ofNat 128 destination) (BitVec.ofNat 128 (v6Src f.bytes)) ∧
      ErrorFrame6 cfg rep.error quoted f

/-- The ring of a host after the room check of a report about a packet that came with `q` owed. -/
structure ReportRoom6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (t : Nat) (timeout : Bool)
    (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (left : Whole.State) (drops : List StackBoundary.Frame) :
    Prop where
  prefix_ : ReportPrefix mem cfg host q now t ring left drops
  /-- A Time Exceeded finds its place without a message dropped. -/
  whole : timeout = true → left = q ∧ drops = []

/-- What is left of a host after a report about a packet that came with `q` owed. -/
structure ReportLeft6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (t : Nat) (timeout : Bool)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (owe : Option StackBoundary.Frame)
    (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (left : Whole.State) (drops : List StackBoundary.Frame) : Prop
    extends ReportRoom6 mem cfg host q now t timeout ring left drops where
  core : HostSameCore host h'
  last : h'.limit.last.val ≤ max host.limit.last.val now.val
  owes : Owes mem h'.icmp (left.owed ++ owe.toList)
  size : h'.icmp.size = host.icmp.size
  room : timeout = false → owe = none ∨ ring.len.val < ring.most.val
  limit : LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList)

section
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {now : U64} {t : Nat} {timeout : Bool}

/-- A report that ends before the room check changes nothing. -/
theorem ReportLeft6.unneeded (owes : Owes mem host.icmp q.owed) (limit : LimitInv host.limit q.errors6) :
    ReportLeft6 mem cfg host q now t timeout host none host.icmp q [] where
  prefix_ := .unneeded
  whole _ := ⟨rfl, rfl⟩
  core := hostSameCore_refl host
  last := le_max_left _ _
  owes := by simpa using owes
  size := rfl
  room _ := .inl rfl
  limit := by simpa using limit

/-- The room check of `reportFrom6`, which a Time Exceeded skips: whether the message is `placed`. -/
structure PlacedReport6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (t : Nat) (timeout : Bool)
    (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (left : Whole.State) (drops : List StackBoundary.Frame)
    (placed : Bool) : Prop extends ReportRoom6 mem cfg host q now t timeout ring left drops where
  run : ∀ send : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
    (if timeout then send host
     else do let (placed, settled) ← Host.room_for_answer mem host now; if placed then send settled else ok settled) =
    if placed then send { host with icmp := ring } else ok { host with icmp := ring }
  owes : Owes mem ring left.owed
  count : ring.count = host.icmp.count
  most : ring.most = host.icmp.most
  size : ring.size = host.icmp.size
  full : placed = false → timeout = false ∧ ring.most.val ≤ ring.len.val ∧
    Host.room_for_answer mem host now = ok (false, { host with icmp := ring })
  room : placed = true → timeout = false → ring.len.val < ring.most.val
  free : host.icmp.most.val ≤ host.icmp.count.val → placed = true → ring.len.val < ring.count.val

theorem report_room6 (checks : ReportRoomAtClock mem cfg host q now t) (owes : Owes mem host.icmp q.owed)
    (place : timeout = true → host.icmp.len.val < host.icmp.count.val) :
    ∃ ring left drops placed, PlacedReport6 mem cfg host q now t timeout ring left drops placed := by
  cases timeout with
  | true => exact ⟨host.icmp, q, [], true, {
      prefix_ := .unneeded, whole := fun _ => ⟨rfl, rfl⟩, run := fun _ => rfl, owes, count := rfl, most := rfl
      size := rfl, full := nofun, room := fun _ => nofun, free := fun _ _ => place rfl }⟩
  | false =>
    obtain ⟨ring, left, drops, placed, checked⟩ := checks
    have ran := checked.run
    rw [IpEffect.room_for_answer_eq] at ran
    have placedIs : decide (ring.len < ring.most) = placed := by
      split at ran
      · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨room, rfl⟩ := Library.ok_pair_inj ran; exact room
      · rw [bind_ok] at ran
        obtain ⟨room, same⟩ := Library.ok_pair_inj ran
        rw [same] at room; exact room
    exact ⟨ring, left, drops, placed, {
      prefix_ := .checked checked, whole := nofun
      run := fun send => by rw [ite_eq_right Bool.false_ne_true, checked.run, bind_ok]; rfl
      owes := checked.owes, count := checked.count, most := checked.most, size := checked.size
      full := fun none_ => ⟨rfl, Nat.le_of_not_lt (of_decide_eq_false (placedIs.trans none_)), none_ ▸ checked.run⟩
      room := fun some_ _ => of_decide_eq_true (placedIs.trans some_)
      free := fun most some_ => by
        have := show ring.len.val < ring.most.val from of_decide_eq_true (placedIs.trans some_)
        rw [checked.count]; rw [show ring.most = host.icmp.most from checked.most] at this; omega }⟩

end

end IpLayerV6
