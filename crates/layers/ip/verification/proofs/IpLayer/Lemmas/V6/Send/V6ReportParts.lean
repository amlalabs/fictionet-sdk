import IpLayer.Effect.Host.Room
import IpLayer.Lemmas.MessageLost
import IpLayer.Top.Routed.ReportRoom
import IpLayer.Lemmas.V6.Send.V6SendSpec3

/-! # The parts of `v6.report`

`reportFrom6` is the call once the source of the message is chosen, `quoted6` its quote (`quoted6_reads`), `reportTold6` the rest: room
for the message (`report_room6`), the limit on the rate of errors, and the message (`reportSent6`). `Told6From` and `Reported6` say what
the call leaves: a message, or the reason why there is none. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerTop IpLayerV4 IpLayerFrontFitting Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- The first 1232 octets of `[inv0, inv1, inv2]` in three pieces, and the length of a message that quotes them, for `tell`. -/
def quoted6 {R : Type} (inv0 inv1 inv2 : Slice U8) (tell : Slice U8 → Slice U8 → Slice U8 → Usize → Result R) : Result R := do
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
  let i7 ← v6.HEADER + 8#usize
  let i8 := Slice.len first
  let i9 ← i7 + i8
  let i10 := Slice.len second
  let i11 ← i9 + i10
  let i12 := Slice.len third
  let length ← i11 + i12
  tell first second third length

/-- The limit on the rate of errors, and the message from `from_` with the quote `[first, second, third]`. -/
def reportSent6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (error : fictionet_proto_ip.icmp.Message) (source from_ : U128) (first second third : Slice U8)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := do
  let (allowed, limit) ← icmp.Limit.take host.limit now
  if allowed then v6.send mem { host with limit } (source, from_) error (Array.make 3#usize [first, second, third])
  else ok { host with limit }

/-- Room for `len` octets of a report, then `send`. A Time Exceeded has its place already; any other report makes sure of one first. -/
def reportTold6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (timeout : Bool) (len : Usize)
    (send : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6))
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  if timeout then do
    let (room, ring) ← icmp.Icmp.make_room mem host.icmp 0#usize len
    if room then send { host with icmp := ring } else ok { host with icmp := ring }
  else do
    let (room, settled) ← Host.room_for_answer mem host now len
    if room then send settled else ok settled

/-- The call once the source `from_` of the message is chosen. -/
def reportFrom6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (now : U64) (inv0 inv1 inv2 : Slice U8) (rep : v6.Report6) (source from_ : U128) :
    Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := do
  let hop ← Host.next_hop6 mem host source
  if core.option.Option.is_none hop then ok host
  else quoted6 inv0 inv1 inv2 fun first second third length =>
    reportTold6 mem now rep.timeout length (reportSent6 mem now rep.error source from_ first second third) host

/-- `[first, second, third]` are the first 1232 octets of `[inv0, inv1, inv2]`, and a message that quotes them has `length` octets. -/
structure Quoted6 (inv0 inv1 inv2 first second third : Slice U8) (length : Usize) : Prop where
  quote : wire (first.val ++ second.val ++ third.val) = (wire (inv0.val ++ inv1.val ++ inv2.val)).take 1232
  octets : length.val = 48 + first.length + second.length + third.length
  short : first.length + second.length + third.length = min (inv0.length + inv1.length + inv2.length) 1232

theorem quoted6_reads (inv0 inv1 inv2 : Slice U8) : ∃ first second third length, Quoted6 inv0 inv1 inv2 first second third length ∧
    ∀ {R : Type} (tell : Slice U8 → Slice U8 → Slice U8 → Usize → Result R),
      quoted6 inv0 inv1 inv2 tell = tell first second third length := by
  have header : v6.HEADER = 40#usize := IpLayerTop.v6_header_eq
  obtain ⟨most, hmost, mostv⟩ := Library.sub_ok v6.MTU_MIN v6.HEADER (by rw [IpEffect.v6_MTU_MIN_eq, header]; decide)
  replace mostv : most.val = 1240 := by rw [mostv, IpEffect.v6_MTU_MIN_eq, header]; rfl
  obtain ⟨room, hroom, roomv⟩ := Library.sub_ok most 8#usize (by rw [mostv]; decide)
  replace roomv : room.val = 1232 := by rw [roomv, mostv]; rfl
  obtain ⟨first, hfirst, firstv, firstl⟩ := ok_of_spec (cut_spec inv0 room)
  obtain ⟨rem1, hrem1, rem1v⟩ := Library.sub_ok room (Slice.len first) (by show first.length ≤ _; omega)
  replace rem1v : rem1.val = 1232 - first.length := by rw [rem1v, roomv]; rfl
  obtain ⟨second, hsecond, secondv, secondl⟩ := ok_of_spec (cut_spec inv1 rem1)
  obtain ⟨rem2, hrem2, rem2v⟩ := Library.sub_ok rem1 (Slice.len second) (by show second.length ≤ _; omega)
  replace rem2v : rem2.val = 1232 - first.length - second.length := by rw [rem2v, rem1v]; rfl
  obtain ⟨third, hthird, thirdv, thirdl⟩ := ok_of_spec (cut_spec inv2 rem2)
  have word : 1280 ≤ Usize.max := by scalar_tac
  obtain ⟨at0, hat0, at0v⟩ := Library.usize_add_ok v6.HEADER 8#usize (by rw [header]; scalar_tac)
  replace at0v : at0.val = 48 := by rw [at0v, header]; rfl
  obtain ⟨at1, hat1, at1v⟩ := Library.usize_add_ok at0 (Slice.len first) (by show _ + first.length ≤ _; omega)
  replace at1v : at1.val = 48 + first.length := by rw [at1v, at0v]; rfl
  obtain ⟨at2, hat2, at2v⟩ := Library.usize_add_ok at1 (Slice.len second) (by show _ + second.length ≤ _; omega)
  replace at2v : at2.val = 48 + first.length + second.length := by rw [at2v, at1v]; rfl
  obtain ⟨length, hlength, lengthv⟩ := Library.usize_add_ok at2 (Slice.len third) (by show _ + third.length ≤ _; omega)
  replace lengthv : length.val = 48 + first.length + second.length + third.length := by rw [lengthv, at2v]; rfl
  refine ⟨first, second, third, length, ⟨?_, lengthv, by omega⟩, fun tell => ?_⟩
  · have second_ : 1232 - inv0.length = 1232 - first.length := by omega
    have third_ : 1232 - inv0.length - inv1.length = 1232 - first.length - second.length := by omega
    rw [← wire_take, take_append3, firstv, secondv, thirdv, roomv, rem1v, rem2v]
    exact (congrArg₂ (fun a b => wire (inv0.val.take 1232 ++ inv1.val.take a ++ inv2.val.take b)) second_ third_).symm
  · exact v6_step_bind hmost (v6_step_bind hroom (v6_step_bind hfirst (v6_step_bind rfl (v6_step_bind hrem1
      (v6_step_bind hsecond (v6_step_bind rfl (v6_step_bind hrem1 (v6_step_bind hrem2 (v6_step_bind hthird
        (v6_step_bind hat0 (v6_step_bind hat1 (v6_step_bind hat2 (v6_step_bind hlength rfl)))))))))))))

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
        Host.place_for_answer mem host now = ok (false, h')) ∨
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
        Host.place_for_answer mem host now = ok (false, h')) ∨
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
  core : HostSameCore mem { host with icmp := ring } h'
  last : h'.limit.last.val ≤ max host.limit.last.val now.val
  owes : Owes mem h'.icmp (left.owed ++ owe.toList)
  room : timeout = false → owe = none ∨ ring.len.val < ring.most.val
  limit : LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList)

/-- The host `source` may be told about a packet that it sent to `destination`: the host holds an address to tell it from, and has a
first hop to it. -/
structure Tells6 (e6 : Addresses6) (gw : U128) (cast : fictionet_interface_packets.LinkCast) (rep : v6.Report6)
    (source destination : Nat) : Prop where
  some_ : source ≠ 0
  notLoop : source ≠ 1
  single : v6IsMulticast source = false
  alone : (v6IsMulticast destination = false ∧ cast = .Unicast) ∨ rep.group = true
  held : e6.held ≠ []
  hop : ∃ src : U128, src.val = source ∧ hop6Of gw e6 src ≠ none

/-- What `reportTold6` finds: no place, or a place and the answer of the memory, `room` or not. -/
inductive Asked6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (t : Nat) (timeout : Bool) (len : Usize)
    (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (left : Whole.State) (drops : List StackBoundary.Frame) : Prop
  | full (plain : timeout = false) (full : ring.most.val ≤ ring.len.val)
      (refused : Host.place_for_answer mem host now = ok (false, { host with icmp := ring }))
      (run : ∀ send, reportTold6 mem now timeout len send host = ok { host with icmp := ring })
  | asked {room ring' no} (free : timeout = false → ring.len.val < ring.most.val)
      (asked : IpLayerTop.Asked mem ring left timeout len.val room ring' no)
      (run : ∀ send, reportTold6 mem now timeout len send host =
        if room then send { host with icmp := ring' } else ok { host with icmp := ring' })

section
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {now : U64} {timeout : Bool}

/-- A report that ends before the room check changes nothing. -/
theorem ReportLeft6.unneeded {cfg : HostConfig} {t : Nat} (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) :
    ReportLeft6 mem cfg s.host q now t timeout s.host none s.host.icmp q [] where
  prefix_ := .unneeded
  whole _ := ⟨rfl, rfl⟩
  core := hostSameCore_refl s.host
  last := le_max_left _ _
  owes := by simpa using inv.owed
  room _ := .inl rfl
  limit := by simpa using inv.limit

theorem report_room6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (clock : s.host.now = now) (wide : 1280 ≤ c.mtu.val)
    (place : timeout = true → s.host.icmp.len.val < s.host.icmp.count.val) {len : Usize} (short : len.val ≤ 1280) :
    ∃ ring left drops, ReportRoom6 mem (hostOf c e4 e6 g4 g6) s.host q now now.val timeout ring left drops ∧
      Asked6 mem (hostOf c e4 e6 g4 g6) s.host q now now.val timeout len ring left drops := by
  have data := inv.dataRoom.2 wide
  cases timeout with
  | true =>
    obtain ⟨room, ring, no, run, asked⟩ :=
      inv.asks_timeout (by rw [← inv.placesFrozen, inv.messages]; exact place rfl) (len := len) (by omega)
    exact ⟨_, q, [], ⟨.unneeded, fun _ => ⟨rfl, rfl⟩⟩, .asked nofun asked fun send => by simp [reportTold6, run]⟩
  | false =>
    obtain ⟨ring, left, drops, free, checked⟩ :=
      inv.report_room_at_clock (by rw [clock, callNow_val]; exact Nat.min_le_left _ _) now.val
    have found : ReportRoom6 mem (hostOf c e4 e6 g4 g6) s.host q now now.val false ring left drops := ⟨.checked checked, nofun⟩
    have after := found.prefix_.routed_inv inv
    refine ⟨ring, left, drops, found, ?_⟩
    cases free with
    | false =>
      exact .full rfl (Nat.le_of_not_lt fun free => of_decide_eq_false checked.room_eq.symm (after.room_iff.mpr free)) checked.run
        fun send => by simp [reportTold6, IpEffect.room_for_answer_eq, checked.run]
    | true =>
      have free := of_decide_eq_true checked.room_eq.symm
      obtain ⟨room, ring', no, run, asked⟩ := after.asks_reply free (len := len) (by show _ ≤ s.reasm.data_max.val + 40; omega)
      exact .asked (fun _ => after.room_iff.mp free) asked fun send => by
        simp only [reportTold6, Bool.false_eq_true, ↓reduceIte, IpEffect.room_for_answer_eq, checked.run, bind_ok, Std.uncurry_apply_pair]
        rw [show icmp.Icmp.make_room mem ring ring.kept len = _ from run]
        simp

end

end IpLayerV6
