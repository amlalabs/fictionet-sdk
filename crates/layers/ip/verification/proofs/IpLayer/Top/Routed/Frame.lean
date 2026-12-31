import IpLayer.Inv.IpInv.Fld
import IpLayer.Record.SameTactic
import IpLayer.Lemmas.FrontFitting
import IpLayer.Top.Join.HostParts
import IpLayer.Top.Routed.Inv

/-! # The frame lemma of `RoutedInv`

`RoutedFld` names the fields of `RoutedInv`. A field it shares with `IpInv0` is `base`, with the statement,
the parts read and the frame of `IpInvFrame.Fld`; the others are stated here. `routedInv_iff` checks in both
directions that the fields are exactly `RoutedInv`.

`routedInv_frame`: a step names the native `Part`s and the `SpecPart`s of the rules' state it changes and
proves only the fields that read one of them (`routed_frame_rest`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpRecord IpInvFrame PartFrame

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Whether `RoutedInv` has the field `f` of `IpInv0`, word for word. -/
def sharedFld : Fld → Bool
  | .cfgOk | .redirGateway | .redirStands | .last6 | .reasm | .reasmV4Ok | .owedOk | .paths | .anyIp
  | .routes4Empty | .routes6Empty | .noReports | .six | .sixFit => false
  | _ => true

/-- One field of `RoutedInv`. A `base f` that `RoutedInv` does not have says nothing. -/
inductive RoutedFld where
  | base (f : Fld)
  | cfgOk | redirGateway | routeCache | reasm | owedWire | paths | routes4Take | routes6Take | six | sixValid
  | holdNone
  deriving DecidableEq, Repr

/-- The parts of the native record that each field reads. -/
def RoutedFld.reads : RoutedFld → List Part
  | .base f => match sharedFld f with
    | true => f.reads
    | false => []
  | .cfgOk => []
  | .redirGateway => [.redirect4Set, .redirect4Gw, .redirect4Router, .redirect4Src, .redirect4Dst]
  | .routeCache => [.last4, .last6, .last6Until, .now]
  | .reasm => Fld.reasm.reads
  | .owedWire => []
  | .paths => .redirect4Router :: Fld.paths.reads
  | .routes4Take => [.routes4, .routes4Len, .default4]
  | .routes6Take => [.routes6, .routes6Len, .default6]
  | .six => [.six]
  | .sixValid => [.six]
  | .holdNone => [.reasmHolding, .reasmCount]

/-- The parts of the rules' state that each field reads. -/
def RoutedFld.specReads : RoutedFld → List SpecPart
  | .base f => match sharedFld f with
    | true => f.specReads
    | false => []
  | .reasm => [.reasm]
  | .owedWire => [.owed]
  | .paths => [.paths]
  | .six => [.six]
  | _ => []

/-- Whether `f` reads a part in `changed` or `specChanged`. -/
def RoutedFld.Touched (f : RoutedFld) (changed : List Part) (specChanged : List SpecPart) : Bool :=
  touched f.reads f.specReads changed specChanged

/-- Each field's statement in `RoutedInv`. -/
def RoutedFld.holds (f : RoutedFld)
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config) (e4 : List Cidr4)
    (e6 : Addresses6) (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) : Prop :=
  match f with
  | .base f => match sharedFld f with
    | true => f.holds mem c e4 e6 g4 g6 s q
    | false => True
  | .cfgOk => RoutedConfigOk c e4 e6 g4 g6
  | .redirGateway => s.host.redirect4_set = true →
      RoutedRedirect c e4 r4 s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_gw s.host.redirect4_router
  | .routeCache => RoutedCache c e6 r4 r6 s.host
  | .reasm => ∃ cfg : HostConfig, IpLayerReassemble.ReasmInv mem cfg s.reasm q.reasm
  | .owedWire => ∀ f ∈ q.owed, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧ OwedHeader f.bytes
  | .paths => RoutedPaths c (redirOf s.host) s.host.redirect4_router q.paths
  | .routes4Take => ∃ rows, mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref s.host.routes4 = ok rows ∧
      s.host.routes4_len.val ≤ rows.length ∧
      triedOrder (·.prefix_len) s.host.default4.val (rows.val.take s.host.routes4_len.val) = r4
  | .routes6Take => ∃ rows, mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref s.host.routes6 = ok rows ∧
      s.host.routes6_len.val ≤ rows.length ∧
      triedOrder (·.prefix_len) s.host.default6.val (rows.val.take s.host.routes6_len.val) = r6
  | .six => RoutedSix s.host.six e6 c.gateway6 q.six
  | .sixValid => ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1
  | .holdNone => s.reasm.holding = s.reasm.count

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q' : Whole.State}

/-- The fields are exactly `RoutedInv`. -/
theorem routedInv_iff :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 s q ↔ ∀ f : RoutedFld, f.holds mem c e4 e6 r4 r6 g4 g6 s q := by
  constructor
  · intro h f
    cases f with
    | base f =>
      cases f with
      | memLaws => exact h.memLaws
      | cfgEq => exact h.cfgEq
      | pmax => exact h.pmax
      | addr4 => exact h.addr4
      | addr6 => exact h.addr6
      | groups4Len => exact h.groups4Len
      | groups4Take => exact h.groups4Take
      | groups6Len => exact h.groups6Len
      | groups6Take => exact h.groups6Take
      | last4 => exact h.last4
      | last4Redir => exact h.last4Redir
      | owed => exact h.owed
      | icmpCountHalf => exact h.icmpCountHalf
      | icmpSizeData => exact h.icmpSizeData
      | limit => exact h.limit
      | limit4 => exact h.limit4
      | limitLeNow => exact h.limitLeNow
      | nowBelowMax => exact h.nowBelowMax
      | ident4Key => exact h.ident4Key
      | counts6 => exact h.counts6
      | heldNone => exact h.heldNone
      | expiry6Min => exact h.expiry6Min
      | expiry4Min => exact h.expiry4Min
      | agedLe => exact h.agedLe
      | slotsFrozen => exact h.slotsFrozen
      | ringFrozen => exact h.ringFrozen
      | placesFrozen => exact h.placesFrozen
      | ringPos => exact h.ringPos
      | waits => exact h.waits
      | dataRoom => exact h.dataRoom
      | reassemblyData4 => exact h.reassemblyData4
      | sound => exact h.sound
      | v4Live => exact h.v4Live
      | pmtu => exact h.pmtu
      | pmtu4 => exact h.pmtu4
      | acquiring4 => exact h.acquiring4
      | loopback => exact h.loopback
      | gateway4 => exact h.gateway4
      | timeout4 => exact h.timeout4
      | timeoutHalf => exact h.timeoutHalf
      | sixLen => exact h.sixLen
      | cfgOk | redirGateway | redirStands | last6 | reasm | reasmV4Ok | owedOk | paths | anyIp
      | routes4Empty | routes6Empty | noReports | six | sixFit => exact trivial
    | cfgOk => exact h.cfgOk
    | redirGateway => exact h.redirGateway
    | routeCache => exact h.routeCache
    | reasm => exact h.reasm
    | owedWire => exact h.owedWire
    | paths => exact h.paths
    | routes4Take => exact h.routes4Take
    | routes6Take => exact h.routes6Take
    | six => exact h.six
    | sixValid => exact h.sixValid
    | holdNone => exact h.holdNone
  · intro h
    exact
      { memLaws := h (.base .memLaws),
        cfgEq := h (.base .cfgEq),
        loopback := h (.base .loopback),
        gateway4 := h (.base .gateway4),
        timeout4 := h (.base .timeout4),
        timeoutHalf := h (.base .timeoutHalf),
        cfgOk := h .cfgOk,
        pmax := h (.base .pmax),
        addr4 := h (.base .addr4),
        addr6 := h (.base .addr6),
        groups4Len := h (.base .groups4Len),
        groups4Take := h (.base .groups4Take),
        groups6Len := h (.base .groups6Len),
        groups6Take := h (.base .groups6Take),
        last4 := h (.base .last4),
        last4Redir := h (.base .last4Redir),
        redirGateway := h .redirGateway,
        routeCache := h .routeCache,
        reasm := h .reasm,
        owed := h (.base .owed),
        icmpCountHalf := h (.base .icmpCountHalf),
        icmpSizeData := h (.base .icmpSizeData),
        owedWire := h .owedWire,
        limit := h (.base .limit),
        limit4 := h (.base .limit4),
        limitLeNow := h (.base .limitLeNow),
        nowBelowMax := h (.base .nowBelowMax),
        paths := h .paths,
        ident4Key := h (.base .ident4Key),
        counts6 := h (.base .counts6),
        heldNone := h (.base .heldNone),
        routes4Take := h .routes4Take,
        routes6Take := h .routes6Take,
        expiry6Min := h (.base .expiry6Min),
        expiry4Min := h (.base .expiry4Min),
        agedLe := h (.base .agedLe),
        slotsFrozen := h (.base .slotsFrozen),
        ringFrozen := h (.base .ringFrozen),
        placesFrozen := h (.base .placesFrozen),
        ringPos := h (.base .ringPos),
        waits := h (.base .waits),
        dataRoom := h (.base .dataRoom),
        reassemblyData4 := h (.base .reassemblyData4),
        sound := h (.base .sound),
        v4Live := h (.base .v4Live),
        pmtu := h (.base .pmtu),
        pmtu4 := h (.base .pmtu4),
        acquiring4 := h (.base .acquiring4),
        sixLen := h (.base .sixLen),
        six := h .six,
        sixValid := h .sixValid,
        holdNone := h .holdNone }

/-- A field holds after a step that keeps every part it reads. -/
theorem RoutedFld.frame (f : RoutedFld) (ha : IpAgree f.reads s s') (hq : SpecAgree f.specReads q q')
    (h : f.holds mem c e4 e6 r4 r6 g4 g6 s q) : f.holds mem c e4 e6 r4 r6 g4 g6 s' q' := by
  cases f with
  | base f =>
    simp only [RoutedFld.holds, RoutedFld.reads, RoutedFld.specReads] at ha hq h ⊢
    cases shared : sharedFld f with
    | false => trivial
    | true =>
      rw [shared] at ha hq h
      exact Fld.frame f ha hq h
  | cfgOk => exact h
  | redirGateway =>
    have e0 : s'.host.redirect4_set = s.host.redirect4_set := ha .redirect4Set (by decide)
    have e1 : s'.host.redirect4_gw = s.host.redirect4_gw := ha .redirect4Gw (by decide)
    have e2 : s'.host.redirect4_router = s.host.redirect4_router := ha .redirect4Router (by decide)
    have e3 : s'.host.redirect4_src = s.host.redirect4_src := ha .redirect4Src (by decide)
    have e4 : s'.host.redirect4_dst = s.host.redirect4_dst := ha .redirect4Dst (by decide)
    simpa only [RoutedFld.holds, e0, e1, e2, e3, e4] using h
  | routeCache =>
    have e0 : s'.host.last4 = s.host.last4 := ha .last4 (by decide)
    have e1 : s'.host.last6 = s.host.last6 := ha .last6 (by decide)
    have e2 : s'.host.last6_until = s.host.last6_until := ha .last6Until (by decide)
    have e3 : s'.host.now = s.host.now := ha .now (by decide)
    exact ⟨by rw [e0]; exact h.last4_empty, by rw [e1, e2, e3]; exact h.last6_valid⟩
  | reasm =>
    have table : s'.reasm = s.reasm := reasm_ext (ha .reasmMemory (by decide)) (ha .reasmSlots (by decide))
      (ha .reasmCount (by decide)) (ha .reasmDataMax (by decide)) (ha .reasmHolding (by decide))
      (ha .reasmEarliest (by decide))
    have g0 : q'.reasm = q.reasm := hq .reasm (by decide)
    simpa only [RoutedFld.holds, table, g0] using h
  | owedWire =>
    have g0 : q'.owed = q.owed := hq .owed (by decide)
    simpa only [RoutedFld.holds, g0] using h
  | paths =>
    have e0 : s'.host.redirect4_src = s.host.redirect4_src := ha .redirect4Src (by decide)
    have e1 : s'.host.redirect4_dst = s.host.redirect4_dst := ha .redirect4Dst (by decide)
    have e2 : s'.host.redirect4_tos = s.host.redirect4_tos := ha .redirect4Tos (by decide)
    have e3 : s'.host.redirect4_set = s.host.redirect4_set := ha .redirect4Set (by decide)
    have e4 : s'.host.redirect4_gw = s.host.redirect4_gw := ha .redirect4Gw (by decide)
    have e5 : s'.host.redirect4_router = s.host.redirect4_router := ha .redirect4Router (by decide)
    have g0 : q'.paths = q.paths := hq .paths (by decide)
    have same : redirOf s'.host = redirOf s.host := by simp only [redirOf, e0, e1, e2, e3, e4]
    simpa only [RoutedFld.holds, same, e5, g0] using h
  | routes4Take =>
    have e0 : s'.host.routes4 = s.host.routes4 := ha .routes4 (by decide)
    have e1 : s'.host.routes4_len = s.host.routes4_len := ha .routes4Len (by decide)
    have e2 : s'.host.default4 = s.host.default4 := ha .default4 (by decide)
    simpa only [RoutedFld.holds, e0, e1, e2] using h
  | routes6Take =>
    have e0 : s'.host.routes6 = s.host.routes6 := ha .routes6 (by decide)
    have e1 : s'.host.routes6_len = s.host.routes6_len := ha .routes6Len (by decide)
    have e2 : s'.host.default6 = s.host.default6 := ha .default6 (by decide)
    simpa only [RoutedFld.holds, e0, e1, e2] using h
  | six =>
    have e0 : s'.host.six = s.host.six := ha .six (by decide)
    have g0 : q'.six = q.six := hq .six (by decide)
    simpa only [RoutedFld.holds, e0, g0] using h
  | sixValid =>
    have e0 : s'.host.six = s.host.six := ha .six (by decide)
    simpa only [RoutedFld.holds, e0] using h
  | holdNone =>
    have e0 : s'.reasm.holding = s.reasm.holding := ha .reasmHolding (by decide)
    have e1 : s'.reasm.count = s.reasm.count := ha .reasmCount (by decide)
    simpa only [RoutedFld.holds, e0, e1] using h

/-- A step that changes only the native parts `changed` and the parts `specChanged` of the rules' state keeps
every field of `RoutedInv` that reads none of them. -/
theorem routedInv_frame (h : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (changed : List Part)
    (specChanged : List SpecPart) (same : ∀ p, p ∉ changed → p.Same s s')
    (specSame : ∀ p, p ∉ specChanged → p.Same q q')
    (rest : ∀ f : RoutedFld, f.Touched changed specChanged = true →
      f.holds mem c e4 e6 r4 r6 g4 g6 s' q') :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 s' q' := by
  refine routedInv_iff.2 fun f => ?_
  cases ht : f.Touched changed specChanged with
  | true => exact rest f ht
  | false =>
    exact f.frame (fun p hp => same p (untouched_parts ht p hp))
      (fun p hp => specSame p (untouched_spec ht p hp)) (routedInv_iff.1 h f)

/-- Leave one goal for each touched field of `RoutedInv`, tagged with its name. -/
macro "routed_frame_rest" : tactic =>
  `(tactic| (intro f hf; cases f; (case' base g => cases g); all_goals first
      | (exfalso; revert hf; decide)
      | (try dsimp (config := { proj := false, zeta := false }) only
          [RoutedFld.holds, sharedFld, IpInvFrame.Fld.holds])))

/-- The clock may move on: nothing but the times it bounds reads it. -/
theorem RoutedInv.withNow (h : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) {now : U64}
    (forward : s.host.now.val ≤ now.val) (below : now.val < U64.max) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := { s.host with now := now } } q :=
  routedInv_frame h [.now] [] (by ip_frame_same) (by ip_frame_same) (by
    routed_frame_rest
    case limitLeNow => exact Nat.le_trans h.limitLeNow forward
    case nowBelowMax => exact below
    case agedLe => exact Nat.le_trans h.agedLe forward
    case routeCache =>
      exact ⟨h.routeCache.last4_empty, fun src dst nh same => by
        obtain ⟨own, t₀, early, hop, valid⟩ := h.routeCache.last6_valid src dst nh same
        exact ⟨own, t₀, Nat.le_trans early forward, hop, valid⟩⟩)

/-- The host owes other messages and has other error limits and counters: `frames` come to those it owed, and `more` to the
times of its ICMPv6 errors. -/
theorem RoutedInv.owing (h : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    {o : icmp.Limit × icmp.Limit × icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 × id4.Identifications ×
      id6.Identifications}
    {frames : List StackBoundary.Frame} {more : List Nat} (last : o.1.last.val ≤ s.host.now.val)
    (owes : Owes mem o.2.2.1 (q.owed ++ frames)) (count : o.2.2.1.count = s.host.icmp.count)
    (most : o.2.2.1.most = s.host.icmp.most)
    (size : o.2.2.1.size = s.host.icmp.size) (key : o.2.2.2.1.key = s.host.ident4.key)
    (limit : LimitInv o.1 (q.errors6 ++ more))
    (limit4 : o.2.1.tokens.val ≤ 10)
    {fragmented : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)}
    (counts : IpLayerId6.Counts6 o.2.2.2.2 fragmented)
    (wire : ∀ f ∈ frames, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧ OwedHeader f.bytes)
    (places : Whole.State.taken { q with owed := q.owed ++ frames } ≤ q.slots) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := withOwed s.host o }
      { q with owed := q.owed ++ frames, errors6 := q.errors6 ++ more, sent6Frag := fragmented } :=
  routedInv_frame h [.limit, .limit4, .icmpQueue, .icmpBytes, .icmpStart, .icmpLen, .ident4, .ident6]
    [.owed, .errors6, .sent6Frag]
    (by ip_frame_same [count, most, size]) (by ip_frame_same) (by
      routed_frame_rest
      case waits => exact places
      case limitLeNow => exact last
      case owed => exact owes
      case ident4Key => exact key.trans h.ident4Key
      case counts6 => exact counts
      case limit => exact limit
      case limit4 => exact limit4
      case owedWire =>
        intro f member
        exact (List.mem_append.mp member).elim (h.owedWire f) (wire f))

/-- The reassembly table changes: only an IPv6 reassembly is new in `entries`. -/
theorem RoutedInv.with_table (h : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    {table : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {entries : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    {cfg : HostConfig} (holds : IpLayerReassemble.ReasmInv mem cfg table entries)
    (sound : ∀ e ∈ entries, IpLayerRuns.Sound e.2)
    (added : ∀ e ∈ entries, e ∈ q.reasm ∨ ∃ s d i, e.1 = .v6 s d i)
    (count : table.count = s.reasm.count) (data_max : table.data_max = s.reasm.data_max)
    (holding : table.holding = s.reasm.holding) (places : Whole.State.taken { q with reasm := entries } ≤ q.slots) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with reasm := table } { q with reasm := entries } :=
  routedInv_frame h [.reasmMemory, .reasmSlots, .reasmEarliest] [.reasm]
    (by ip_frame_same [count, data_max, holding]) (by ip_frame_same) (by
      routed_frame_rest
      case waits => exact places
      case reasm => exact ⟨cfg, holds⟩
      case sound => exact fun k r member => sound _ member
      case v4Live =>
        intro src dst proto id r member
        rcases added _ member with old | ⟨_, _, _, six⟩
        · exact h.v4Live src dst proto id r old
        · cases six)

/-- The table holds `kept`, a part of what it held. -/
theorem RoutedInv.ending (h : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    {table : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {kept : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    {cfg : HostConfig} (holds : IpLayerReassemble.ReasmInv mem cfg table kept) (part : kept.Sublist q.reasm)
    (count : table.count = s.reasm.count) (data_max : table.data_max = s.reasm.data_max)
    (holding : table.holding = s.reasm.holding) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with reasm := table } { q with reasm := kept } :=
  h.with_table holds (fun e member => h.sound e.1 e.2 (part.subset member)) (fun _ member => .inl (part.subset member))
    count data_max holding ((taken_kept (q := q) (q' := { q with reasm := kept }) (.refl _) part.length_le).trans h.waits)

/-- While a datagram is put together, the Time Exceeded it may come to has its place. -/
theorem RoutedInv.place (h : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (some_ : 0 < q.reasm.length) :
    s.host.icmp.len.val < s.host.icmp.count.val := by
  have waits := h.waits
  unfold Whole.State.taken Whole.State.waiting at waits
  rw [h.placesFrozen, ← h.messages]; omega

end IpLayerTop
