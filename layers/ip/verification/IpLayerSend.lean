import IpLayerQueue
import IpLayerPmtu4
import IpLayerReassemble
import IpLayerRuns
import LayerRfc
import Ip.Facts.HostPaths

/-! # IP send, prepare, emit, unsent, pull, want, wake, max_sizes4, and recoverability

Defines `IpInv` (linking `Ip` with universal MTU, dynamic multicast groups,
1-entry IPv4 Redirect cache, and full IPv4/IPv6 reassembly to
`RfcFormIpHost.Whole.State`), proves unconditional `Recoverable` (draining both
`q.reasm` and `q.owed`) and `Finished`, and proves `pull`, `want`, `wake`,
`prepare` (parameterized by `Ip.expire`), `emit`, `unsent`, `max_sizes4`,
`header`, and `wrap` against `FictionetSpec.Ip.Host.Whole.Step` with zero
`SendOk` hypotheses and zero fixed-MTU literals. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerSend

/-! ## Request reading and core invariants -/

/-- A translated `IpSend` with its payload octets, read as `rfc/ip`'s `Send`.
Definitionally equal to `RfcFormIpReading.ipSendOf`. -/
abbrev sendOf := RfcFormIpReading.ipSendOf

private theorem ipWire_eq_wire (l : List U8) : RfcFormIpReading.ipWire l = wire l := rfl

/-- An owed ICMP frame `f` is ready for `Whole.Step.out`: within the host's
link MTU `c.mtu` (an IPv6 one must also fit its path when it goes, `out`, or is
dropped, `outTooBig`), with TOS 0,
carrying an atomic unfragmented IPv4 datagram (`DF=1, MF=0, FO=0`) when IPv4,
and its next hop is a valid `FirstHop` with `CacheAfterSend` preserving
`PathsInv c redir` from any `PathsInv c redir` state. -/
def OwedFrameOk (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32))
    (f : StackBoundary.Frame) : Prop :=
  let is6 := decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6)
  let k := if is6 then Whole.key6 f.bytes else Whole.key4 f.bytes
  f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧
  (is6 = false → (∃ d, ipv4Meaning f.bytes false true = some d ∧
    d.header.df = true ∧ d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0) ∧
    byteAt f.bytes 0 / 16 = 4) ∧
  ∀ st, PathsInv c redir st → FirstHop (hostOf c e4 e6 g4 g6) st k f.nextHop ∧
    ∃ st', CacheAfterSend (hostOf c e4 e6 g4 g6) st k f.nextHop st' ∧ PathsInv c redir st'

/-- The IPv6 Path MTU entries `t` as they hold at the host's clock: an entry
counts while an IPv6 path MTU was learned and it has not expired
(`Host::payload_max6`, `holds6`); any other reads as empty. -/
def live6 {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (t : List Pmtu6) : List Pmtu6 :=
  t.map fun e => if h.learned_pmtu.2 = true ∧
    IpLayerPmtu.held6 e h.now h.config.path_mtu_expiry_ms.2 = true then e else IpLayerPmtu.none6

/-- The IPv6 Path MTU arena of `h`: 61 entries in use (the reading's slots,
`RfcFormIpReading.ipPmtuPath6`), whose live entries are the PMTU records
`paths` (RFC 8201 5.2), each within its bounds. -/
def Pmtu6Inv {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (mtu : Nat)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (paths : List PathEntry) : Prop :=
  ∃ t, mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref h.pmtu6 = ok t ∧
    h.path_mtu_entries.2.val = 61 ∧ 61 ≤ t.length ∧
    paths = IpLayerPmtu.pmtuPaths (live6 h (t.val.take 61)) ∧
    IpLayerPmtu.TableOk mtu (t.val.take 61)

/-- The IPv4 path MTU arena of `h`: 61 entries in use, read at the host's clock
as the cache `cache` (`IpLayerPmtu.ipv4CacheOf`), every occupied entry at
least 68 (RFC 791). -/
def Pmtu4Inv {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (cache : Whole.Pmtu4Cache) : Prop :=
  ∃ t, mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst.as_ref h.pmtu4 = ok t ∧
    h.path_mtu_entries.1.val = 61 ∧ 61 ≤ t.length ∧
    cache = IpLayerPmtu.ipv4CacheOf h t ∧
    ∀ row ∈ t.val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val

/-- `Pmtu6Inv` depends only on the arena, its count, the IPv6 learned flag,
the clock and the IPv6 expiry. -/
theorem Pmtu6Inv.frame {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} {mtu : Nat}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} {paths paths' : List PathEntry}
    (inv : Pmtu6Inv mem mtu h paths) (hp : paths' = paths) (h6 : h'.pmtu6 = h.pmtu6)
    (hn : h'.path_mtu_entries = h.path_mtu_entries) (hl : h'.learned_pmtu.2 = h.learned_pmtu.2)
    (hnow : h'.now = h.now) (hx : h'.config.path_mtu_expiry_ms = h.config.path_mtu_expiry_ms) :
    Pmtu6Inv mem mtu h' paths' := by
  obtain ⟨t, ht, hc, hlen, hps, hok⟩ := inv
  refine ⟨t, by rw [h6]; exact ht, by rw [hn]; exact hc, hlen, ?_, hok⟩
  rw [hp, hps]
  simp only [live6, hl, hnow, hx]

/-- `Pmtu4Inv` depends only on the arena, its count, the IPv4 learned flag and the clock. -/
theorem Pmtu4Inv.frame {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} {cache : Whole.Pmtu4Cache}
    (inv : Pmtu4Inv mem h cache) (h4 : h'.pmtu4 = h.pmtu4)
    (hn : h'.path_mtu_entries = h.path_mtu_entries) (hl : h'.learned_pmtu.1 = h.learned_pmtu.1)
    (hnow : h'.now = h.now) :
    Pmtu4Inv mem h' cache := by
  obtain ⟨t, ht, hc, hlen, hcache, hfloor⟩ := inv
  refine ⟨t, by rw [h4]; exact ht, by rw [hn]; exact hc, hlen, ?_, hfloor⟩
  rw [hcache]
  funext i
  simp only [IpLayerPmtu.ipv4CacheOf, hl, hnow]

/-- `live6` keeps every slot. -/
theorem live6_length {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (t : List Pmtu6) :
    (live6 h t).length = t.length := by simp [live6]

/-- A slot of `live6`: the entry while it holds, else empty. -/
theorem slot_live6 {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (t : List Pmtu6) (i : Nat) :
    IpLayerPmtu.slot (live6 h t) i =
      if h.learned_pmtu.2 = true ∧
        IpLayerPmtu.held6 (IpLayerPmtu.slot t i) h.now h.config.path_mtu_expiry_ms.2 = true
      then IpLayerPmtu.slot t i else IpLayerPmtu.none6 := by
  unfold IpLayerPmtu.slot live6
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases t[i]? with _ | e
  · simp [IpLayerPmtu.held6, IpLayerPmtu.none6]
  · simp

/-- `Host::pmtu6_entries`: the first `path_mtu_entries.1` entries of the arena. -/
theorem pmtu6_entries_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) {t : Slice Pmtu6}
    (ht : mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref h.pmtu6 = ok t)
    (hn : h.path_mtu_entries.2.val ≤ t.length) :
    ∃ e : Slice Pmtu6, Host.pmtu6_entries mem h = ok e ∧ e.val = t.val.take h.path_mtu_entries.2.val := by
  unfold Host.pmtu6_entries
  rcases hc : h.path_mtu_entries with ⟨n4, n⟩
  rw [hc] at hn
  simp only [ht, bind_ok, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]
  show ∃ e, (if n.val ≤ t.length then ok (Slice.from (List.slice 0 n.val t.val) _) else fail Error.panic) = ok e ∧ _
  rw [ite_eq_left hn]
  exact ⟨_, rfl, by simp [List.slice]⟩

/-- `Host::payload_max6` on 61 entries: the link's payload, or less when the
live entry the destination picks says less. -/
theorem payload_max6_live {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) {t : Slice Pmtu6}
    (ht : mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref h.pmtu6 = ok t)
    (hn : h.path_mtu_entries.2.val = 61) (hlen : 61 ≤ t.length) (d : U128) :
    ∃ r : U32, Host.payload_max6 mem h d = ok r ∧
      r.val = (if (IpLayerPmtu.slot (live6 h (t.val.take 61)) (d.val % 61)).mtu.val = 0
        then h.payload_max.2.val
        else min ((IpLayerPmtu.slot (live6 h (t.val.take 61)) (d.val % 61)).mtu.val - 40)
          h.payload_max.2.val) := by
  rw [slot_live6]
  unfold Host.payload_max6
  rcases hl : h.learned_pmtu with ⟨b4, b⟩
  rcases hp : h.payload_max with ⟨l4, link⟩
  cases b
  · exact ⟨link, rfl, by simp [IpLayerPmtu.none6]⟩
  · obtain ⟨e, he, hev⟩ := pmtu6_entries_spec mem h ht (by omega)
    rw [hn] at hev
    have helen : e.length = 61 := by
      simp only [Slice.length, hev, List.length_take]; simp only [Slice.length] at hlen; omega
    obtain ⟨r, hr, hrv⟩ := IpLayerPmtu.path_payload6_spec e link d h.now h.config.path_mtu_expiry_ms.2
    refine ⟨r, ?_, ?_⟩
    · simp only [he, bind_ok]
      rcases hx : h.config.path_mtu_expiry_ms with ⟨x4, x⟩
      rw [hx] at hr
      exact hr
    · rw [hrv, helen, hev]
      simp only [show (61 : Nat) ≠ 0 by decide, ↓reduceIte, true_and]
      by_cases hb : IpLayerPmtu.held6 (IpLayerPmtu.slot (List.take 61 t.val) (d.val % 61)) h.now
          h.config.path_mtu_expiry_ms.2 = true
      · have hnz : (IpLayerPmtu.slot (List.take 61 t.val) (d.val % 61)).mtu.val ≠ 0 := by
          intro h0
          simp [IpLayerPmtu.held6, h0] at hb
        simp [hb, hnz]
      · simp [hb, IpLayerPmtu.none6]

theorem millis_eq : fictionet_core.MILLIS_PER_SECOND = 1000#u64 := by
  unfold fictionet_core.MILLIS_PER_SECOND; rfl

/-- The clock a call at `now` leaves: the later of the host's and the call time
(`fictionet_core::layer::call_time`). -/
theorem callEff_val (now h : U64) :
    (if ipCallNow now > h then ipCallNow now else h).val = max (min now.val (U64.max - 1)) h.val := by
  rw [← ipCallNow_val]
  split_ifs with hgt
  · have : h.val < (ipCallNow now).val := hgt
    omega
  · have : ¬ h.val < (ipCallNow now).val := hgt
    omega

/-- Core invariant linking an `Ip` state `s` to `RfcFormIpHost.Whole.State` `q`
on memory `mem` and host configuration `(c, e4, e6, g4, g6)`. -/
structure IpInv0 {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State) : Prop where
  memLaws : MemLaws mem
  cfgEq : s.host.config = c
  cfgOk : ConfigOk c e4 e6 g4 g6
  pmax : s.host.payload_max.1.val = c.mtu.val - 20 ∧
    s.host.payload_max.2.val = min ((q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 - 40) 65535 ∧
    (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 = IpLayerPmtu.hostMtu6 s.host ∧
    min c.mtu.val 1280 ≤ (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 ∧
    (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 ≤ c.mtu.val
  addr4 : ∃ s4, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref s.host.v4 = ok s4 ∧
    s.host.v4_len.val ≤ s4.length ∧ s4.val.take s.host.v4_len.val = e4
  addr6 : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6 = ok s6 ∧
    s.host.v6_len.val ≤ s6.length ∧ s6.val.take s.host.v6_len.val = e6
  /-- The joined IPv4 groups are the first `groups4_len` of the group arena, within the
  `multicast_groups.0` the layout gives it. -/
  groups4 : ∃ sg, mem.coreconvertAsRefSelf_Groups4SliceU32Inst.as_ref s.host.groups4 = ok sg ∧
    s.host.groups4_len.val ≤ s.host.multicast_groups.1.val ∧ s.host.multicast_groups.1.val ≤ sg.length ∧
    sg.val.take s.host.groups4_len.val = g4
  /-- The joined IPv6 groups, likewise within `multicast_groups.1`. -/
  groups6 : ∃ sg, mem.coreconvertAsRefSelf_Groups6SliceU128Inst.as_ref s.host.groups6 = ok sg ∧
    s.host.groups6_len.val ≤ s.host.multicast_groups.2.val ∧ s.host.multicast_groups.2.val ≤ sg.length ∧
    sg.val.take s.host.groups6_len.val = g6
  last4 : ∀ d nh, s.host.last4 = (d, some nh) →
    s.host.redirect4_set = false ∧
    ∀ src tos, src.val / 2 ^ 24 ≠ 0 → e4.any (fun e => decide (e.address = src)) = true →
      hop4For c e4 none src d tos = some nh
  last4Redir : s.host.redirect4_set = true → s.host.last4 = (0#u32, none)
  /-- A cached IPv4 hop was cached for the host's one address (`Host::cache_hop4`), so
  `Host::header_for` may skip the ownership check for that source. -/
  last4Source : ∀ d nh, s.host.last4 = (d, some nh) →
    e4.any (fun e => decide (e.address = s.host.last4_source)) = true
  last6 : ∀ src dst nh, s.host.last6 = (src, dst, some nh) →
    e6.any (fun e => decide (e.address = src)) = true ∧ hop6Of c.gateway6 e6 dst = some nh
  reasm : ReasmInv mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm
  reasmV4Ok : ∀ k r, (k, r) ∈ q.reasm → (∃ s d p i, k = .v4 s d p i) →
    ∀ redir st, PathsInv c redir st →
      V4ExpirableWith (hostOf c e4 e6 g4 g6) st (OwedFrameOk c e4 e6 g4 g6 redir) r
  owed : Owes mem s.host.icmp q.owed
  icmpCountHalf : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max
  icmpSize : c.mtu.val ≤ s.host.icmp.size.val ∧ s.host.icmp.size.val ≤ 65535
  owedOk : ∀ f ∈ q.owed, OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f
  limit : LimitInv s.host.limit q.errors6
  limit4 : s.host.limit4.tokens.val ≤ 10
  limitNow : s.host.limit.last.val ≤ s.host.now.val
  paths : PathsInv c (redirOf s.host) q.paths
  sent4Atomic : ∀ p ∈ q.sent4, Ipv4Atomic p.2
  heldNone : q.held = none
  defaults : c.any_ip = false ∧ s.host.routes4_len = 0#usize ∧ s.host.routes6_len = 0#usize
  /-- What `Ip::build` fixes and no call changes: the spec's slot count and reply ring are the Rust's, and
  the reassembly data room covers `EMTU_R` (the build check `data_max + 20 ≥ max 576 mtu`). -/
  frozen : q.slots = s.reasm.count.val ∧ q.ring = s.host.icmp.count.val ∧
    FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ s.reasm.data_max.val + 20
  /-- No reassembly in the table can leave without a timed event: none is finished or defective
  (`IpLayerRuns.Sound`). -/
  sound : ∀ k r, (k, r) ∈ q.reasm → IpLayerRuns.Sound r
  /-- Only IPv6 reassemblies are abandoned: `Reasm::abandon` is called only by `v6::gather`, so an IPv4 slot
  found by key is always gathering. -/
  v4Live : ∀ s d p i r, (Key.v4 s d p i, r) ∈ q.reasm → r.abandoned = false
  /-- The IPv6 Path MTU entries are the PMTU records of `q.paths` (RFC 8201 5.2), each within
  its bounds. -/
  pmtu : Pmtu6Inv mem c.mtu.val s.host q.paths.paths
  /-- The IPv4 transport query sees the current tagged cache and its MTU floor. -/
  pmtu4 : Pmtu4Inv mem s.host q.pmtu4
  /-- The native and formal hosts admit acquisition datagrams in the same mode. -/
  acquiring4 : q.acquiring4 = (match s.host.acquiring4 with | .No => false | .OnLink => true)

/-- `IpInv0` and no slot of the reassembly table is held (the held slot of an arrival that completed a datagram
is the one case where `IpInv0` holds and this does not). -/
structure IpInv {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State) : Prop
    extends IpInv0 mem c e4 e6 g4 g6 s q where
  holdNone : s.reasm.holding = s.reasm.count

/-- Changing the acquisition mode advances the formal host by the same setting. -/
theorem set_acquiring4_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (acquiring : Bool) :
    ∃ s' q', Ip.set_acquiring4 mem s acquiring = ok s' ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.setAcquiring4 acquiring) q' ∧
      IpInv mem c e4 e6 g4 g6 s' q' := by
  let s' := { s with host := { s.host with acquiring4 := if acquiring then .OnLink else .No } }
  let q' := { q with acquiring4 := acquiring }
  refine ⟨s', q', ?_, rfl, { hinv with acquiring4 := ?_ }⟩
  · cases acquiring <;> rfl
  · cases acquiring <;> rfl

/-- An IPv6 link notice changes the effective MTU and native payload limit. -/
theorem link_parameters_inv {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State) (inv : IpInv mem c e4 e6 g4 g6 s q)
    (p : fictionet_interface_packets.LinkParameters) :
    ∃ host q', Host.link_parameters mem s.host p = ok host ∧ host.now = s.host.now ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.linkMtu (RfcFormIpReading.ipLinkParametersOf p)) q' ∧
      IpInv mem c e4 e6 g4 g6 { s with host := host } q' := by
  obtain ⟨lo, hi⟩ := hostOf_mtu4_ge_576 inv.cfgOk
  obtain ⟨host, run, fields⟩ := host_link_parameters_spec mem s.host p
    (by rw [inv.cfgEq]; exact lo) (by rw [inv.cfgEq]; exact hi)
  let seen := RfcFormIpReading.ipLinkParametersOf p
  let q' := { q with linkMtu6 := linkMtuAfter c.mtu.val q.linkMtu6 seen }
  have step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.linkMtu seen) q' := rfl
  by_cases valid : 1280 ≤ p.link_mtu.val
  · obtain ⟨mtu, payload, shape⟩ := ite_eq_left valid ▸ fields
    rw [inv.cfgEq] at mtu
    have current : (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 = host.link_mtu6.val := by
      simp only [q', Whole.State.cfg6, HostConfig.withLinkMtu6, linkMtuAfter, seen,
        RfcFormIpReading.ipLinkParametersOf, hostOf_mtu6, valid, ↓reduceIte, Option.getD_some, mtu, Nat.min_comm]
    have nonzero : host.link_mtu6 ≠ 0#u32 := by
      intro eq
      rw [eq] at mtu
      have zero : (0#u32 : U32).val = 0 := rfl
      rw [zero] at mtu
      omega
    have limit : host.payload_max.2.val =
        min ((q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 - 40) 65535 := by
      rw [current, payload, mtu]
      omega
    have bound : min c.mtu.val 1280 ≤ (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 ∧
        (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 ≤ c.mtu.val := by
      rw [current, mtu]
      omega
    refine ⟨host, q', run, by rw [shape], step, ?_⟩
    rw [shape]
    refine { inv with pmax := ⟨inv.pmax.1, limit, ?_, bound⟩ }
    change (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 =
      (if host.link_mtu6 = 0#u32 then s.host.config.mtu.val else host.link_mtu6.val)
    rw [ite_eq_right nonzero]
    exact current
  · have same : host = s.host := by simpa only [ite_eq_right valid] using fields
    subst host
    have unchanged : q' = q := by
      simp only [q', linkMtuAfter, seen, RfcFormIpReading.ipLinkParametersOf, ite_eq_right valid]
    exact ⟨s.host, q', run, rfl, step, unchanged.symm ▸ inv⟩

/-- The frozen facts survive a step that changes neither the counts nor the data room. -/
theorem IpInv0.frozen_of {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} {q q' : Whole.State}
    (hinv : IpInv0 mem c e4 e6 g4 g6 s q)
    (hs : q'.slots = q.slots) (hr : q'.ring = q.ring)
    (hc : s'.reasm.count = s.reasm.count) (hi : s'.host.icmp.count = s.host.icmp.count)
    (hd : s'.reasm.data_max = s.reasm.data_max) :
    q'.slots = s'.reasm.count.val ∧ q'.ring = s'.host.icmp.count.val ∧
      FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ s'.reasm.data_max.val + 20 := by
  obtain ⟨a, b, d⟩ := hinv.frozen
  exact ⟨by rw [hs, hc]; exact a, by rw [hr, hi]; exact b, by rw [hd]; exact d⟩

/-- EMTU_S of a path: the PMTU estimate for IPv6 (RFC 8201), the link MTU for
IPv4 (no RFC 1191 discovery). -/
theorem sendLimit_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (st : HostPaths) (k : PathKey) :
    st.sendLimit (hostOf c e4 e6 g4 g6) k =
      if k.ipv6 then st.estimate (hostOf c e4 e6 g4 g6) k else c.mtu.val := by
  unfold HostPaths.sendLimit discovers
  cases k.ipv6 <;> simp [hostOf, RfcFormIpReading.ipHostOf]

private theorem sendLimit_cfg6_v4 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (q : Whole.State) (w : Bytes) :
    q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key4 w) = c.mtu.val := by
  simp [HostPaths.sendLimit, discovers, Whole.key4, Whole.State.cfg6,
    HostConfig.withLinkMtu6, hostOf, RfcFormIpReading.ipHostOf]

/-- IPv6 path estimates allow at least the configured lower bound. The link
and the payload length field separately cap what can be sent now. -/
theorem sendLimit6_bounds {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    (hp : PathsInv c redir st) {k : PathKey} (hk : k.ipv6 = true) :
    min c.mtu.val 1280 ≤ st.sendLimit (hostOf c e4 e6 g4 g6) k ∧
      st.sendLimit (hostOf c e4 e6 g4 g6) k ≤ c.mtu.val := by
  rw [sendLimit_hostOf, ite_eq_left_of_eq_true _ _ (eq_true hk)]
  exact IpLayerPmtu.estimate_bounds _ c.mtu.val rfl hp.2.1 hk

/-- Under `PathsInv`, a frame within the least of the link MTU and 1280 octets
fits every path. -/
theorem fits_sendLimit {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    (hp : PathsInv c redir st) (k : PathKey) {n : Nat} (hn : n ≤ min c.mtu.val 1280) :
    n ≤ st.sendLimit (hostOf c e4 e6 g4 g6) k := by
  cases hk : k.ipv6
  · rw [sendLimit_hostOf, hk]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have := (sendLimit6_bounds (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6) hp hk).1; omega

/-- The estimate of IPv6 path `k` from the entries `s.host.pmtu6` (`IpInv.pmtu`). -/
theorem sendLimit6_entry {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} (q : Whole.State) {t : List Pmtu6} (ht : t.length = 61)
    (hst : q.paths.paths = IpLayerPmtu.pmtuPaths t) {k : PathKey} (hk : k.ipv6 = true) :
    q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) k =
      (if (IpLayerPmtu.slot t (IpLayerPmtu.slotOf k.destination)).mtu.val = 0 then
        (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
       else (IpLayerPmtu.slot t (IpLayerPmtu.slotOf k.destination)).mtu.val) := by
  obtain ⟨he, hs⟩ := IpLayerPmtu.estimate_entry (q.cfg6 (hostOf c e4 e6 g4 g6)) rfl rfl ht hst hk
  rw [hs, he]

theorem fitsCurrentLink6 {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {redir : Option (U32 × U32 × U8 × U32)}
    {q : Whole.State} {k : PathKey} (hk : k.ipv6 = true) {n : Nat}
    (paths : PathsInv c redir q.paths) (small : n ≤ min c.mtu.val 1280)
    (floor : min c.mtu.val 1280 ≤ (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6)
    (bounded : (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 ≤ c.mtu.val) :
    n ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
      (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) k) := by
  let cfg := q.cfg6 (hostOf c e4 e6 g4 g6)
  have limit : q.paths.sendLimit cfg k = q.paths.estimate cfg k := by
    simp [HostPaths.sendLimit, discovers, hk, cfg, Whole.State.cfg6, HostConfig.withLinkMtu6, hostOf, RfcFormIpReading.ipHostOf]
  refine Nat.le_min.mpr ⟨small.trans floor, ?_⟩
  rw [limit]
  exact small.trans (IpLayerPmtu.estimate_bounds_effective cfg floor bounded paths.2.1 hk).1

private theorem payloadWithinLinkCap {p cap link path : Nat}
    (hcap : cap = min (link - 40) 65535) (payload : p + 40 = min 65575 (min link path)) :
    p ≤ cap := by omega

/-- `Host.payload_max6` under `IpInv`: the least of the link MTU and the
estimate of any IPv6 path to `d`, less the 40-octet header (RFC 8201 5.4). -/
theorem payload_max6_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State) (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (d : U128) (src : List UInt8) (tos : Nat) :
    ∃ r : U32, Host.payload_max6 mem s.host d = ok r ∧
      r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) := by
  obtain ⟨hlo, _⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  obtain ⟨t, ht, hn, hlen, hps, hok⟩ := hinv.pmtu
  obtain ⟨r, hr, hrv⟩ := payload_max6_live mem s.host ht hn hlen d
  refine ⟨r, hr, ?_⟩
  have htl : (live6 s.host (t.val.take 61)).length = 61 := by
    rw [live6_length, List.length_take]; simp only [Slice.length] at hlen; omega
  rw [sendLimit6_entry q htl hps rfl]
  have hslot : IpLayerPmtu.slotOf (natBytes 16 d.val) = d.val % 61 :=
    IpLayerPmtu.slotOf_natBytes d.val (by have := d.hmax; simpa using this)
  simp only [hslot]
  have hm2 := hinv.pmax.2.1
  have floor := hinv.pmax.2.2.2.1
  by_cases h0 : (IpLayerPmtu.slot (live6 s.host (t.val.take 61)) (d.val % 61)).mtu.val = 0
  · simp only [h0, ↓reduceIte] at hrv ⊢
    omega
  · simp only [h0, ↓reduceIte] at hrv ⊢
    have hmem : IpLayerPmtu.slot (live6 s.host (t.val.take 61)) (d.val % 61) ∈ t.val.take 61 := by
      have hlive := slot_live6 s.host (t.val.take 61) (d.val % 61)
      split_ifs at hlive with hh
      · rw [hlive]
        exact IpLayerPmtu.slot_mem (by
          rw [List.length_take]; simp only [Slice.length] at hlen
          have := Nat.mod_lt d.val (show 0 < 61 by decide); omega)
      · exact absurd (by rw [hlive]; rfl) h0
    obtain ⟨lo, hi⟩ := hok _ hmem h0
    omega

/-- `Host.hop6_for` passes on what `Host.route6_for` refuses. -/
theorem hop6_for_err {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (d : U128)
    (e : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal)
    (hr : Host.route6_for mem h rq d = ok (.Err e)) : Host.hop6_for mem h rq d = ok (.Err e) := by
  unfold Host.hop6_for; rw [hr, bind_ok]

/-- `Host.hop6_for` with no next hop. -/
theorem hop6_for_none {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (d : U128)
    (hr : Host.route6_for mem h rq d = ok (.Ok none)) : Host.hop6_for mem h rq d = ok (.Ok none) := by
  unfold Host.hop6_for; rw [hr, bind_ok]
  simp [core.option.Option.is_some]

/-- `Host.hop6_for` with a next hop: never a payload longer than the path allows. -/
theorem hop6_for_some {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (d : U128) (a : fictionet_core.addresses.Address)
    (hr : Host.route6_for mem h rq d = ok (.Ok (some a))) (r : U32)
    (hp : Host.payload_max6 mem h d = ok r) :
    Host.hop6_for mem h rq d =
      if rq.payload > r then ok (.Err (.Never .TooLarge)) else ok (.Ok (some a)) := by
  unfold Host.hop6_for
  rw [hr, bind_ok]
  simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, hp, bind_ok]

theorem hostOf_mdl_pos (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) :
    0 < (hostOf c e4 e6 g4 g6).mdl := by
  simp [hostOf, RfcFormIpReading.ipHostOf]

theorem id_unique_of_atomic (mdl : Nat) (hmdl : 0 < mdl)
    (sent4 : List (Nat × Ipv4Datagram)) (hat : ∀ p ∈ sent4, Ipv4Atomic p.2) :
    Ipv4IdentificationUnique mdl sent4 := by
  refine ⟨hmdl, ?_⟩
  intro i j t1 t2 d1 d2 _ hi _ hna1
  exact absurd (hat (t1, d1) (List.mem_of_getElem? hi)) hna1

theorem id_unique_append_atomic (mdl t : Nat) (hmdl : 0 < mdl)
    (sent4 : List (Nat × Ipv4Datagram)) (dg : Ipv4Datagram)
    (hat : ∀ p ∈ sent4, Ipv4Atomic p.2) (hdg : Ipv4Atomic dg) :
    Ipv4IdentificationUnique mdl (sent4 ++ [(t, dg)]) := by
  apply id_unique_of_atomic mdl hmdl
  intro p hp
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hp with hm | rfl
  · exact hat p hm
  · exact hdg

/-- When `Host.cache_hop4` evicts an active IPv4 Redirect cache entry because a
different `(src, dst, tos)` flow is sent while `icmp.len = 0`, `CacheAfterSend`
allows dropping the old redirect from `st.routes` so `PathsInv c none st'` holds. -/
theorem firstHop4_of_hop4For_evict (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (rs rd : U32) (rt : U8) (rg : U32)
    (st : HostPaths) (hp : PathsInv c (some (rs, rd, rt, rg)) st)
    (src dst : U32) (tos : U8) (hne : ¬ (rs = src ∧ rd = dst ∧ rt = tos))
    (y : U32) (hhop : hop4For c e4 (some (rs, rd, rt, rg)) src dst tos = some y) :
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    FirstHop (hostOf c e4 e6 g4 g6) st k (natBytes 4 y.val) ∧
      ∃ st', CacheAfterSend (hostOf c e4 e6 g4 g6) st k (natBytes 4 y.val) st' ∧
        PathsInv c none st' := by
  have hbase := firstHop4_of_hop4For c e4 e6 g4 g6 (some (rs, rd, rt, rg)) st hp src dst tos
  rw [hhop] at hbase
  obtain ⟨hfh, _⟩ := hbase
  obtain ⟨hf, hpa, _, _⟩ := hp
  intro k
  refine ⟨hfh, ?_⟩
  unfold hop4For at hhop
  have hd_eq : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
      direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
    simp only [direct]; exact direct4_indep c e4 e6 g4 g6 _ _
  by_cases hdir : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = true
  · have hdt : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = true :=
      hd_eq.trans hdir
    let st' : HostPaths := { st with routes := [] }
    refine ⟨st', ⟨rfl, rfl, rfl, (fun _ h => nomatch h), fun h => by rw [hdt] at h; exact Bool.noConfusion h⟩,
      ⟨hf, hpa, (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩⟩
  · have hdf_b : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false :=
      Bool.eq_false_iff.mpr hdir
    simp only [hdf_b, Bool.false_eq_true, ↓reduceIte, hne] at hhop
    by_cases hg : c.gateway4 = 0#u32
    · simp [hg] at hhop
    · simp only [hg, ↓reduceIte, Option.some.injEq] at hhop
      subst hhop
      let st' : HostPaths := { st with routes := [⟨k, natBytes 4 c.gateway4.val⟩] }
      refine ⟨st', ⟨rfl, rfl, rfl, fun e he => by
          simp only [st', List.mem_singleton] at he; exact Or.inr he,
          fun _ => by simp [st', HostPaths.route, k]⟩,
        ⟨hf, hpa, fun e he => by
          simp only [st', List.mem_singleton] at he; subst he
          exact ⟨fun h => by simp [k] at h, fun _ => Or.inr ⟨hg, rfl⟩⟩,
          fun _ _ _ _ h => nomatch h⟩⟩

/-! ## `pull`, `want`, `wake`, `prepare`, `emit`, `unsent`, `max_sizes4` -/

theorem pull_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (now : U64) :
    Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.pull
      mem s now = ok (.Nothing, s) := rfl

theorem wake_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    ∃ w : U64,
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w ∧
      (q.owed ≠ [] → w.val = 0) ∧
      (s.host.want_wake = 0#u64 → w.val = 0) ∧
      (q.owed = [] → w.val = min s.host.want_wake.val s.reasm.earliest.val) ∧
      (q.owed = [] → s.host.want_wake = core.num.U64.MAX →
        w = s.reasm.earliest ∧ (q.reasm = [] ↔ w.val = U64.max)) ∧
      (q.owed = [] → w.val = U64.max →
        q.reasm = [] ∧ s.host.want_wake = core.num.U64.MAX) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
  have hlen : q.owed.length = s.host.icmp.len.val := hinv.owed.2.2.2.2.2.1
  obtain ⟨hrw, hiff, _⟩ := reasm_wake_spec mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm hinv.reasm
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  by_cases hgt : s.host.icmp.len > 0#usize
  · have hne : q.owed ≠ [] := by
      intro hnil; rw [hnil] at hlen; simp only [List.length_nil] at hlen; scalar_tac
    refine ⟨0#u64, by simp [hgt], fun _ => rfl, fun _ => rfl,
      fun hnil => absurd hnil hne, fun hnil _ => absurd hnil hne, fun hnil _ => absurd hnil hne⟩
  · have hz : s.host.icmp.len.val = 0 := by scalar_tac
    have hnil : q.owed = [] := List.eq_nil_of_length_eq_zero (by omega)
    let w : U64 := if s.host.want_wake < s.reasm.earliest then s.host.want_wake else s.reasm.earliest
    have hw_ok : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w := by
      unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
      simp only [hgt, ↓reduceIte, hrw, bind_ok]
      dsimp only [w]; split_ifs <;> rfl
    have hw_min : w.val = min s.host.want_wake.val s.reasm.earliest.val := by
      dsimp only [w]; split_ifs <;> scalar_tac
    refine ⟨w, by simpa [Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake] using hw_ok,
      fun h => absurd hnil h, ?_, fun _ => hw_min, ?_, ?_⟩
    · intro h0; rw [hw_min, h0]; simp
    · intro _ hmax
      have hnot : ¬ (s.host.want_wake < s.reasm.earliest) := by
        have h1 : s.host.want_wake.val = U64.max := by rw [hmax, hmax64]
        have h2 : s.reasm.earliest.val ≤ U64.max := by scalar_tac
        scalar_tac
      have hwe : w = s.reasm.earliest := by dsimp only [w]; simp [hnot]
      exact ⟨hwe, by rw [hwe]; exact hiff⟩
    · intro _ hwmax
      rw [hw_min] at hwmax
      have h1 : s.host.want_wake.val ≤ U64.max := by scalar_tac
      have h2 : s.reasm.earliest.val ≤ U64.max := by scalar_tac
      have hww_max : s.host.want_wake.val = U64.max := by omega
      have hea_max : s.reasm.earliest.val = U64.max := by omega
      exact ⟨hiff.mpr hea_max, UScalar.eq_of_val_eq (by rw [hww_max, hmax64])⟩

theorem emit_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State) (now : U64) (t : Nat)
    (f : StackBoundary.Frame) (rest : List StackBoundary.Frame) (out : Slice U8)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (howed : q.owed = f :: rest)
    (hlen : out.length = f.bytes.length)
    (hfit : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
      f.bytes.length ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes))) :
    ∃ s' out' q',
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit mem s now out = ok (s', out') ∧
      out'.length = f.bytes.length ∧
      wire out'.val = f.bytes ∧
      s'.host.now.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
      s'.host.icmp.count = s.host.icmp.count ∧
      s'.reasm = s.reasm ∧ q'.reasm = q.reasm ∧ q'.owed = rest ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.out t f) q' ∧
      IpInv mem c e4 e6 g4 g6 s' q' := by
  have howed_mem : f ∈ q.owed := by rw [howed]; exact List.mem_cons_self
  obtain ⟨hflen, hftos, hfv4, hfhop⟩ := hinv.owedOk f howed_mem
  obtain ⟨eff, _, htick, heff_val', hh'⟩ := host_tick_val mem s.host now
  subst hh'
  have heff_val : eff.val = max (min now.val (U64.max - 1)) s.host.now.val := by
    rw [heff_val', Nat.max_comm]
  have heff_ge : s.host.now.val ≤ eff.val := by omega
  obtain ⟨q_icmp, out', hpop, hout_len, hout_wire, howes', hcnt, hsz⟩ :=
    pop_into_spec mem s.host.icmp f rest out (howed ▸ hinv.owed) hlen
  obtain ⟨hfh, paths', hcache, hpaths'⟩ := hfhop q.paths hinv.paths
  let s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
    { s with host := { s.host with now := eff, icmp := q_icmp } }
  have hemit : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit mem s now out =
      ok (s', out') := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
    rw [htick, bind_ok]
    change (icmp.Icmp.pop_into mem s.host.icmp out >>= fun (i, out1) =>
      ok ({ s with host := { s.host with now := eff, icmp := i } }, out1)) = ok (s', out')
    rw [hpop, bind_tc_ok]
  by_cases his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true
  · let q' : Whole.State :=
      { q with owed := rest, paths := paths',
               sent6 := q.sent6 ++ [(source6 f.bytes, destination6 f.bytes)] }
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.out t f) q' := by
      refine ⟨rest, paths', howed, ?_, ?_, hfh, hcache, ?_⟩
      · simpa only [his6, ↓reduceIte] using Nat.le_trans (hfit his6) (Nat.min_le_left _ _)
      · simpa only [his6, ↓reduceIte] using Nat.le_trans (hfit his6) (Nat.min_le_right _ _)
      · simp [his6, q']
    have hinv' : IpInv mem c e4 e6 g4 g6 s' q' :=
      { hinv with
        owed := howes',
        icmpCountHalf := by rw [hcnt]; exact hinv.icmpCountHalf,
        icmpSize := by rw [hsz]; exact hinv.icmpSize,
        owedOk := fun x hx => hinv.owedOk x (by rw [howed]; exact List.mem_cons_of_mem _ hx),
        limitNow := Nat.le_trans hinv.limitNow heff_ge,
        paths := hpaths', frozen := hinv.frozen_of rfl rfl rfl hcnt rfl,
        -- NOT PROVED: the clock moved to `eff`; an IPv6 PMTU entry that expired in between
        -- (native expiry, `holds6`) leaves `live6`, but `.out` keeps every PMTU record.
        -- RULING calls.md #3 (2026-12-03): keep native PMTU expiry (Linux = RFC 1191 6.3 / RFC 8201 5.3). Expiry is the spec's increase step; IpInv must let path-MTU records expire across clock moves; config premise path_mtu_expiry_ms >= 300000; spec stamps tooBigAt only on a decrease (witness run first).
        pmtu := sorry,
        -- NOT PROVED: likewise an expired IPv4 entry leaves `ipv4CacheOf`, but `.out` keeps `pmtu4`.
        -- RULING calls.md #3 (2026-12-03): keep native PMTU expiry (Linux = RFC 1191 6.3 / RFC 8201 5.3). Expiry is the spec's increase step; IpInv must let path-MTU records expire across clock moves; config premise path_mtu_expiry_ms >= 300000; spec stamps tooBigAt only on a decrease (witness run first).
        pmtu4 := sorry }
    exact ⟨s', out', q', hemit, hout_len, hout_wire, heff_val, hcnt, rfl, rfl, rfl, hstep, hinv'⟩
  · have his6_f : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false :=
      Bool.eq_false_iff.mpr his6
    have hflen4 : f.bytes.length ≤ c.mtu.val := hflen
    obtain ⟨dg, hdg, hdf, hmf, hfo⟩ := (hfv4 his6_f).1
    have hdg_at : Ipv4Atomic dg := ⟨hdf, hmf, hfo⟩
    have huniq' : Ipv4IdentificationUnique (hostOf c e4 e6 g4 g6).mdl (q.sent4 ++ [(t, dg)]) :=
      id_unique_append_atomic _ t (hostOf_mdl_pos c e4 e6 g4 g6) q.sent4 dg hinv.sent4Atomic hdg_at
    let q' : Whole.State :=
      { q with owed := rest, paths := paths', sent4 := q.sent4 ++ [(t, dg)] }
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.out t f) q' := by
      refine ⟨rest, paths', howed, ?_, ?_, hfh, hcache, ?_⟩
      · simp [his6_f, hostOf, RfcFormIpReading.ipHostOf, hflen4]
      · simp only [his6_f, Bool.false_eq_true, ↓reduceIte]
        rw [sendLimit_cfg6_v4]; exact hflen4
      · simp only [his6_f, Bool.false_eq_true, ↓reduceIte]
        exact ⟨dg, hdg, by simpa [hfo] using huniq', by simp [q', hfo]⟩
    have hinv' : IpInv mem c e4 e6 g4 g6 s' q' :=
      { hinv with
        owed := howes',
        icmpCountHalf := by rw [hcnt]; exact hinv.icmpCountHalf,
        icmpSize := by rw [hsz]; exact hinv.icmpSize,
        owedOk := fun x hx => hinv.owedOk x (by rw [howed]; exact List.mem_cons_of_mem _ hx),
        limitNow := Nat.le_trans hinv.limitNow heff_ge,
        paths := hpaths',
        sent4Atomic := fun p hp => by
          simp only [q', List.mem_append, List.mem_singleton] at hp
          rcases hp with hm | rfl
          · exact hinv.sent4Atomic p hm
          · exact hdg_at,
        frozen := hinv.frozen_of rfl rfl rfl hcnt rfl,
        -- NOT PROVED: as in the IPv6 case, the clock moved and `.out` keeps every PMTU record.
        -- RULING calls.md #3 (2026-12-03): keep native PMTU expiry (Linux = RFC 1191 6.3 / RFC 8201 5.3). Expiry is the spec's increase step; IpInv must let path-MTU records expire across clock moves; config premise path_mtu_expiry_ms >= 300000; spec stamps tooBigAt only on a decrease (witness run first).
        pmtu := sorry,
        -- RULING calls.md #3 (2026-12-03): keep native PMTU expiry (Linux = RFC 1191 6.3 / RFC 8201 5.3). Expiry is the spec's increase step; IpInv must let path-MTU records expire across clock moves; config premise path_mtu_expiry_ms >= 300000; spec stamps tooBigAt only on a decrease (witness run first).
        pmtu4 := sorry }
    exact ⟨s', out', q', hemit, hout_len, hout_wire, heff_val, hcnt, rfl, rfl, rfl, hstep, hinv'⟩

theorem unsent_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State) (now : U64)
    (why : fictionet_interface_datagrams.SendRefusal)
    (f : StackBoundary.Frame) (rest : List StackBoundary.Frame)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (howed : q.owed = f :: rest) :
    ∃ s' q',
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem s now why = ok s' ∧
      s'.host.now = s.host.now ∧
      s'.host.icmp.count = s.host.icmp.count ∧
      s'.reasm = s.reasm ∧ q'.reasm = q.reasm ∧ q'.owed = rest ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.outUnsent f (sendRefusalOf why)) q' ∧
      IpInv mem c e4 e6 g4 g6 s' q' := by
  obtain ⟨q_icmp, hpop, howes', hcnt, hsz⟩ := pop_spec mem s.host.icmp f rest (howed ▸ hinv.owed)
  let s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { s with host := { s.host with icmp := q_icmp } }
  let q' : Whole.State := { q with owed := rest }
  have hunsent : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem s now why =
      ok s' := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
    rw [hpop]; simp [s']
  have howed_mem : f ∈ q.owed := by rw [howed]; exact List.mem_cons_self
  have hfh := ((hinv.owedOk f howed_mem).2.2.2 q.paths hinv.paths).1
  have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.outUnsent f (sendRefusalOf why)) q' :=
    ⟨rest, howed, hfh, rfl⟩
  have hinv' : IpInv mem c e4 e6 g4 g6 s' q' :=
    { hinv with
      owed := howes',
      icmpCountHalf := by rw [hcnt]; exact hinv.icmpCountHalf,
      icmpSize := by rw [hsz]; exact hinv.icmpSize,
      owedOk := fun x hx => hinv.owedOk x (by rw [howed]; exact List.mem_cons_of_mem _ hx),
      frozen := hinv.frozen_of rfl rfl rfl hcnt rfl }
  exact ⟨s', q', hunsent, rfl, hcnt, rfl, rfl, rfl, hstep, hinv'⟩

/-- RFC 1122 3.4 `GET_MAXSIZES` API call (`Ip.max_sizes4`) refines `Whole.Step.maxSizes`. -/
theorem max_sizes4_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (now : U64) (query : U32 × U32 × U8)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    ∃ ans : U32 × U32,
      Ip.max_sizes4 mem s now query = ok ans ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.maxSizes ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩
          ans.1.val ans.2.val) q := by
  obtain ⟨hlo, hhi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  have hcfg := hinv.cfgEq
  have hrecv : (hostOf c e4 e6 g4 g6).emtu4 = s.host.config.mtu.val := by
    rw [hcfg]
    simp only [hostOf, RfcFormIpReading.ipHostOf, ipv4MinReassembly]
    omega
  have hsend : q.paths.sendLimit (hostOf c e4 e6 g4 g6)
      ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩ =
        s.host.config.mtu.val := by
    rw [sendLimit_hostOf, hcfg]
    rfl
  obtain ⟨t, ht, hn, hlen, hcache, hfloor⟩ := hinv.pmtu4
  obtain ⟨ans, hans, hspec⟩ := IpLayerPmtu.max_sizes4_observed mem s now query (hostOf c e4 e6 g4 g6) q.paths
    ht hn hlen (by rw [hcfg]; exact hlo) (by rw [hcfg]; exact hhi)
    (by rw [hcfg]; exact hinv.pmax.1) hrecv hsend
    (fun hz => hfloor _ (by
      rw [IpLayerPmtu.pathSlot4_eq _ _ _ (by
        have := Nat.mod_lt query.2.1.val (show 0 < 61 by decide); simp only [Slice.length] at hlen; omega)]
      exact List.getElem_mem _) hz)
  refine ⟨ans, hans, ?_, rfl⟩
  rw [hcache]
  exact hspec

/-! ## Universal recoverability and finished states -/

private theorem drain_owed (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) :
    ∀ (fs : List StackBoundary.Frame) (t : Nat) (l : List Whole.Ev) (q : Whole.State),
      Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q →
      Whole.OnTimeLog (hostOf c e4 e6 g4 g6) ipChoices
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time l →
      q.owed = fs → q.reasm = [] → q.held = none → PathsInv c redir q.paths →
      (∀ p ∈ q.sent4, Ipv4Atomic p.2) →
      (∀ f ∈ fs, OwedFrameOk c e4 e6 g4 g6 redir f) →
      ∃ ext q',
        Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) (l ++ ext) q' ∧
        Whole.OnTimeLog (hostOf c e4 e6 g4 g6) ipChoices
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time (l ++ ext) ∧
        (∀ e ∈ ext, (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).Own e) ∧
        (∀ e ∈ ext, ∀ t', (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some t' → t ≤ t') ∧
        q'.owed = [] ∧ q'.reasm = [] ∧ q'.held = none := by
  intro fs
  induction fs with
  | nil =>
    intro t l q hrun hlog hnil hreasm hheld _ _ _
    exact ⟨[], q, by simpa using hrun, by simpa using hlog, (fun _ h => by cases h), (fun _ h => by cases h), hnil, hreasm, hheld⟩
  | cons f rest ih =>
    intro t l q hrun hlog hcons hreasm hheld hpaths hat hokfs
    obtain ⟨hflen, _, hfv4, hfhop⟩ := hokfs f List.mem_cons_self
    obtain ⟨hfh, paths', hcache, hpaths'⟩ := hfhop q.paths hpaths
    have hstep_ex : ∃ ev q1, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev q1 ∧
        (ev = .out t f ∨ ev = .outTooBig t f) ∧
        q1.owed = rest ∧ q1.reasm = [] ∧ q1.held = none ∧ PathsInv c redir q1.paths ∧
        (∀ p ∈ q1.sent4, Ipv4Atomic p.2) := by
      by_cases his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true
      · by_cases hfit : f.bytes.length ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes))
        · let q1 : Whole.State :=
            { q with owed := rest, paths := paths',
                     sent6 := q.sent6 ++ [(source6 f.bytes, destination6 f.bytes)] }
          refine ⟨.out t f, q1, ⟨rest, paths', hcons, ?_, ?_, hfh, hcache, by simp [his6, q1]⟩,
            Or.inl rfl, rfl, hreasm, hheld, hpaths', hat⟩
          · simpa only [his6, ↓reduceIte] using Nat.le_trans hfit (Nat.min_le_left _ _)
          · simpa only [his6, ↓reduceIte] using Nat.le_trans hfit (Nat.min_le_right _ _)
        · -- RFC 8201 4: the frame outgrew its path; it is dropped.
          refine ⟨.outTooBig t f, { q with owed := rest }, ⟨rest, hcons, his6, by omega, rfl⟩,
            Or.inr rfl, rfl, hreasm, hheld, hpaths, hat⟩
      · have his6_f : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false :=
          Bool.eq_false_iff.mpr his6
        have hflen4 : f.bytes.length ≤ c.mtu.val := hflen
        obtain ⟨dg, hdg, hdf, hmf, hfo⟩ := (hfv4 his6_f).1
        have hdg_at : Ipv4Atomic dg := ⟨hdf, hmf, hfo⟩
        have huniq1 : Ipv4IdentificationUnique (hostOf c e4 e6 g4 g6).mdl (q.sent4 ++ [(t, dg)]) :=
          id_unique_append_atomic _ t (hostOf_mdl_pos c e4 e6 g4 g6) q.sent4 dg hat hdg_at
        let q1 : Whole.State := { q with owed := rest, paths := paths', sent4 := q.sent4 ++ [(t, dg)] }
        refine ⟨.out t f, q1, ⟨rest, paths', hcons, ?_, ?_, hfh, hcache, ?_⟩,
          Or.inl rfl, rfl, hreasm, hheld, hpaths', ?_⟩
        · simp [his6_f, hostOf, RfcFormIpReading.ipHostOf, hflen4]
        · simp only [his6_f, Bool.false_eq_true, ↓reduceIte]
          rw [sendLimit_cfg6_v4]; exact hflen4
        · simp only [his6_f, Bool.false_eq_true, ↓reduceIte]
          exact ⟨dg, hdg, by simpa [hfo] using huniq1, by simp [q1, hfo]⟩
        · intro p hp
          simp only [q1, List.mem_append, List.mem_singleton] at hp
          rcases hp with hm | rfl
          · exact hat p hm
          · exact hdg_at
    obtain ⟨ev, q1, hstep, hev, ho1, hr1, hh1, hp1, hat1⟩ := hstep_ex
    have hrun1 : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
        (l ++ [ev]) q1 := Machines.Rfc.Runs.snoc hrun hstep
    have hlog1 : Whole.OnTimeLog (hostOf c e4 e6 g4 g6) ipChoices
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time (l ++ [ev]) :=
      IpLayerRuns.onTimeLog_snoc hlog hrun (fun _ _ ⟨k, r, hm, _⟩ => by
        rw [hreasm] at hm; cases hm)
    obtain ⟨ext, q', hrun', hlog', hown, htime, ho', hr', hh'⟩ :=
      ih t (l ++ [ev]) q1 hrun1 hlog1 ho1 hr1 hh1 hp1 hat1
        (fun x hx => hokfs x (List.mem_cons_of_mem _ hx))
    refine ⟨ev :: ext, q', ?_, ?_, ?_, ?_, ho', hr', hh'⟩
    · simpa [List.append_assoc] using hrun'
    · simpa [List.append_assoc] using hlog'
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | hm
      · rcases hev with rfl | rfl <;> exact ⟨rfl, rfl⟩
      · exact hown e hm
    · intro e he t' ht'
      simp only [List.mem_cons] at he
      rcases he with rfl | hm
      · rcases hev with rfl | rfl <;>
        · simp only [Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'
          subst ht'; exact le_refl t
      · exact htime e hm t' ht'

/-- `Whole.OnTimeLog` of the IP host spec's own time function. -/
abbrev LogOnTime (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (l : List Whole.Ev) : Prop :=
  Whole.OnTimeLog (hostOf c e4 e6 g4 g6) ipChoices (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time l

/-- In a related state no slot is finished (the finished slot of a run is the held one, and none is held). -/
theorem IpInv0.unfinished {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} {l : List Whole.Ev} {q : Whole.State}
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hinv : IpInv0 mem c e4 e6 g4 g6 s q) :
    ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z := by
  intro e he ⟨n, z, hf⟩
  have := (IpLayerRuns.specInv_of_runs hrun).2 e.1 e.2 n z he hf
  rw [hinv.heldNone] at this
  simp at this

theorem IpInv.unfinished {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} {l : List Whole.Ev} {q : Whole.State}
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z :=
  IpInv0.unfinished hrun hinv.toIpInv0

/-- **A related state whose reassemblies are not past their deadline at `t` can still be finished from
`t`**: expire the slots earliest deadline first, each at its own deadline (all are at `t` or later),
then send what is owed. -/
theorem recoverable_of_not_overdue {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (l : List Whole.Ev) (q : Whole.State)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hinv : IpInv0 mem c e4 e6 g4 g6 s q) (hlog : LogOnTime c e4 e6 g4 g6 l) (t : Nat)
    (hno : ¬ q.Overdue (hostOf c e4 e6 g4 g6) t) :
    (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).Recoverable l t := by
  have hunf := hinv.unfinished hrun
  have hdl : ∀ e ∈ q.reasm, t ≤ e.2.first + timeout (hostOf c e4 e6 g4 g6) e.1 := by
    intro e he
    by_contra hlt
    exact hno ⟨e.1, e.2, he, hunf e he, by omega⟩
  obtain ⟨T, ext1, added, q1, ht_le, hrun1, hlog1, hio1, hadded_ok, hreasm1, howed1,
    hpaths1, _, hs4_1, _, _, hheld1⟩ :=
    reasm_drain_recoverable_with_owe (hostOf c e4 e6 g4 g6) ipChoices
      (OwedFrameOk c e4 e6 g4 g6 (redirOf s.host)) l q t hinv.heldNone hrun hlog hunf hdl
      (fun k r hm hk => hinv.reasmV4Ok k r hm hk (redirOf s.host) q.paths hinv.paths)
  have hok_all : ∀ f ∈ q1.owed, OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f := by
    intro f hf
    rw [howed1, List.mem_append] at hf
    rcases hf with h1 | h2
    · exact hinv.owedOk f h1
    · exact hadded_ok f h2
  obtain ⟨ext2, q2, hrun2, hlog2, hown2, htime2, ho2, hr2, hh2⟩ :=
    drain_owed c e4 e6 g4 g6 (redirOf s.host) q1.owed T (l ++ ext1) q1 hrun1 hlog1 rfl hreasm1 hheld1
      (by rw [hpaths1]; exact hinv.paths) (by rw [hs4_1]; exact hinv.sent4Atomic) hok_all
  refine ⟨ext1 ++ ext2, ?_, ?_, ⟨q2, by simpa [List.append_assoc] using hrun2, ho2, hr2, hh2⟩,
    by rw [← List.append_assoc]; exact hlog2⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨hb, ha, _, _, _⟩ := hio1 e h1
      exact ⟨hb, ha⟩
    · exact hown2 e h2
  · intro e he t0 ht0
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨_, _, _, _, te, htm, hle, _⟩ := hio1 e h1
      rw [htm, Option.some.injEq] at ht0
      omega
    · exact Nat.le_trans ht_le (htime2 e h2 t0 ht0)

/-- **Conversely**, a log that can still be finished from `t` kept its deadlines, and no unfinished reassembly of
the table is past its deadline at `t`: an overdue unfinished slot that is `Sound` has no reason for an untimed
drop, so it could leave only by a timed `expireReasm`, at a time `≥ t`, which `OnTimeLog` forbids. -/
theorem not_overdue_of_recoverable_sound (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (l : List Whole.Ev) (q : Whole.State)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hsound : ∀ k r, (k, r) ∈ q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r) (t : Nat)
    (hrec : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).Recoverable l t) :
    LogOnTime c e4 e6 g4 g6 l ∧ ¬ q.Overdue (hostOf c e4 e6 g4 g6) t := by
  obtain ⟨ext, _, hfrom, ⟨qf, hrunf, _, hreasmf, _⟩, hlogf⟩ := hrec
  refine ⟨IpLayerRuns.onTimeLog_prefix hlogf, ?_⟩
  rintro ⟨k, r, hm, hun, hlate⟩
  have hkey : ∀ (ex : List Whole.Ev), (∃ rest, ext = ex ++ rest) → ∀ q',
      Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) (l ++ ex) q' →
      (k, r) ∈ q'.reasm := by
    intro ex
    induction ex using List.reverseRecOn with
    | nil =>
      intro _ q' h'
      rw [List.append_nil] at h'
      rw [← (IpLayerRuns.runs_det hrun h').1]
      exact hm
    | append_singleton ex0 e ih =>
      intro ⟨rest, hext⟩ q' h'
      rw [← List.append_assoc] at h'
      obtain ⟨q0, h0, hs0⟩ := IpLayerRuns.runs_snoc_inv h'
      have hk0 := ih ⟨e :: rest, by rw [hext]; simp⟩ q0 h0
      exact IpLayerRuns.step_keeps_entry (IpLayerRuns.specInv_of_runs h0) hs0 hk0 hun (hsound k r hm hun)
        hlate
        (fun te hte => hfrom e (by rw [hext]; simp) te hte)
        (fun te hte hov => hlogf (l ++ ex0) e rest q0 te (by rw [hext]; simp) h0 hte hov)
  have := hkey ext ⟨[], by simp⟩ qf hrunf
  rw [hreasmf] at this
  cases this

/-- **Conversely**, a related log that can still be finished from `t` kept its deadlines, and no slot of
the table is past its deadline at `t`. -/
theorem not_overdue_of_recoverable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (l : List Whole.Ev) (q : Whole.State)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (t : Nat)
    (hrec : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).Recoverable l t) :
    LogOnTime c e4 e6 g4 g6 l ∧ ¬ q.Overdue (hostOf c e4 e6 g4 g6) t :=
  not_overdue_of_recoverable_sound c e4 e6 g4 g6 l q hrun (fun k r hm _ => hinv.sound k r hm) t hrec

/-- The `OnTime` obligation of a call whose events `es` are at `c` or untimed, from the state `(l, q0)`, whose
unfinished reassemblies are sound, to the related state `(l ++ es, q)`. -/
theorem onTime_of_runs_sound {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (l es : List Whole.Ev) (q0 q : Whole.State)
    (hrun0 : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q0)
    (hsound0 : ∀ k r, (k, r) ∈ q0.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) (l ++ es) q)
    (hinv : IpInv0 mem c e4 e6 g4 g6 s q) (t : Nat)
    (hat : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).At t es) :
    Machines.Calls.OnTime (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) l es t t := by
  intro hrec
  obtain ⟨hlog, hno⟩ := not_overdue_of_recoverable_sound c e4 e6 g4 g6 l q0 hrun0 hsound0 t hrec
  obtain ⟨hlog', hno'⟩ := IpLayerRuns.onTime_extend hrun0 hrun hlog hno
    (fun e he => by
      cases hte : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e with
      | none => exact Or.inl rfl
      | some te => exact Or.inr (by rw [hat e he te hte]))
  exact recoverable_of_not_overdue mem c e4 e6 g4 g6 s (l ++ es) q hrun hinv hlog' t hno'

/-- The `OnTime` obligation of a call whose events `es` are at `c` or untimed, from the related state
`(l, q0)` to the related state `(l ++ es, q)`. -/
theorem onTime_of_runs {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s0 s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (l es : List Whole.Ev) (q0 q : Whole.State)
    (hrun0 : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q0)
    (hinv0 : IpInv mem c e4 e6 g4 g6 s0 q0)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) (l ++ es) q)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (t : Nat)
    (hat : (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).At t es) :
    Machines.Calls.OnTime (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices) l es t t :=
  onTime_of_runs_sound mem c e4 e6 g4 g6 s l es q0 q hrun0 (fun k r hm _ => hinv0.sound k r hm) hrun
    hinv.toIpInv0 t hat

/-- The reassemblies of a held state that are not finished are those of the state without the held one. -/
theorem held_sound {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {l : List Whole.Ev} {q : Whole.State} {k : FictionetSpec.Ip.Host.Key}
    {r : FictionetSpec.Ip.Host.Reassembly} {n : Nat} {z : FictionetSpec.Ip.Host.Zero}
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hmem : (k, r) ∈ q.reasm) (hfin : Finished r n z)
    (hsound : ∀ k' r', (k', r') ∈ q.reasm.filter (fun e => decide (e.1 ≠ k)) → IpLayerRuns.Sound r') :
    ∀ k' r', (k', r') ∈ q.reasm → (¬ ∃ n z, Finished r' n z) → IpLayerRuns.Sound r' := by
  intro k' r' hm hun
  by_cases hk : k' = k
  · subst hk
    have := IpLayerReassemble.pairwise_unique_val (IpLayerRuns.specInv_of_runs hrun).1 hm hmem
    subst this
    exact absurd ⟨n, z, hfin⟩ hun
  · exact hsound k' r' (List.mem_filter.mpr ⟨hm, by simp [hk]⟩)

theorem finished_of_nil {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (_mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (_s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (l : List Whole.Ev) (q : Whole.State)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hlog : LogOnTime c e4 e6 g4 g6 l)
    (hnil : q.owed = []) (hreasm : q.reasm = []) (hheld : q.held = none) :
    (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).Finished l :=
  ⟨⟨q, hrun, hnil, hreasm, hheld⟩, hlog⟩

/-! ## Building IPv4 & IPv6 packets for `Ipv4Built`, `Ipv6Built`, and `SendResultUp` -/

/-- Construct a valid `Slice U8` of `n` zero bytes plus `pay` (when `n + pay.length ≤ Usize.max`). -/
private def mkBuf (n : Nat) (pay : List UInt8) (h : n + pay.length ≤ Usize.max) : Slice U8 :=
  let l : List U8 := List.replicate n 0#u8 ++ pay.map (fun b => UScalar.mk (ty := .U8) b.toBitVec)
  Slice.from l (by simp only [l, List.length_append, List.length_replicate, List.length_map]; exact h)

private theorem mkBuf_length (n : Nat) (pay : List UInt8) (h : n + pay.length ≤ Usize.max) :
    (mkBuf n pay h).length = n + pay.length := by
  simp [mkBuf, Slice.length]

private theorem mkBuf_drop (n : Nat) (pay : List UInt8) (h : n + pay.length ≤ Usize.max) :
    (wire (mkBuf n pay h).val).drop n = pay := by
  apply List.ext_getElem
  · simp [mkBuf, wire]
  · intro i h1 h2
    simp only [mkBuf, Slice.from_val, wire, List.map_append, List.getElem_drop,
      List.getElem_append_right (by simp : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) (List.replicate n 0#u8)).length ≤ n + i),
      List.length_map, List.length_replicate, Nat.add_sub_cancel_left, List.getElem_map]

private theorem requestOptions4_nil : requestOptions4 [] = some [] := by
  unfold requestOptions4
  have hf : frameIpv4Options 20 [] = { items := [], error := none, padStart := 20, padding := [] } := by
    simp [frameIpv4Options]
  rw [hf]
  rfl

private theorem originatedOptions_nil (me : BitVec 32) (clockMs : Nat) :
    ∃ time, Ipv4OriginatedOptions me clockMs time [] [] :=
  ⟨none, (fun _ h => by cases h), rfl, (fun _ _ _ h _ => by cases h)⟩

private theorem natBytes16_take13 (x : Nat) : (natBytes 16 x).take 13 = natBytes 13 (x / 2 ^ 24) := by
  rw [show (16 : Nat) = 13 + 1 + 1 + 1 from rfl, natBytes_succ, natBytes_succ, natBytes_succ]
  simp only [List.append_assoc]
  rw [List.take_left' (length_natBytes _ _), Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  norm_num

private theorem solicitedNode6_natBytes (x : Nat) (hx : x < 2 ^ 128) :
    solicitedNode6 (natBytes 16 x) = decide (x / 2 ^ 24 = SOLICITED_NODE_PREFIX.val) := by
  have hc : ([0xff, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x01, 0xff] : List UInt8) =
      natBytes 13 SOLICITED_NODE_PREFIX.val := by
    unfold SOLICITED_NODE_PREFIX; decide
  unfold solicitedNode6
  rw [natBytes16_take13, hc, length_natBytes]
  simp only [beq_self_eq_true, Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    exact natBytes_inj 13 _ _ (by simp; omega)
      (by have := SOLICITED_NODE_PREFIX.hmax; unfold SOLICITED_NODE_PREFIX; decide) h
  · intro h; rw [h]

private theorem allRouters6_natBytes (x : Nat) (hx : x < 2 ^ 128) :
    (natBytes 16 x == allRouters6) = decide (x = ALL_ROUTERS6.val) := by
  have hc : allRouters6 = natBytes 16 ALL_ROUTERS6.val := by
    unfold allRouters6 ALL_ROUTERS6; decide
  rw [hc]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; exact natBytes16_inj _ _ hx (by unfold ALL_ROUTERS6; decide) h
  · intro h; rw [h]

/-- `Initialization6Send` reads no payload. -/
private theorem init6_payload (rq : fictionet_interface_datagrams.IpSend U32 Unit) (p p' : List UInt8) :
    Initialization6Send (sendOf rq p) = Initialization6Send (sendOf rq p') := rfl

/-- The native IPv6 initialization test (`initialization6`) answers the spec's
`Initialization6Send` for the same request: an initializing ICMPv6 datagram with Hop Limit
255 to a solicited-node group or to all-routers. -/
private theorem initialization6_eq (rq r : fictionet_interface_datagrams.IpSend U32 Unit)
    (da : Std.Array U8 16#usize) (pay : List UInt8)
    (hdst : rq.destination = .V6 da) (hinit : r.initializing = rq.initializing)
    (hproto : r.protocol = rq.protocol) (hhop : r.hop_limit = rq.hop_limit) :
    initialization6 r (core.num.U128.from_be_bytes da) =
      ok (Initialization6Send (sendOf rq pay)) := by
  obtain ⟨d24, hd24, hd24v⟩ := ok_of_spec (show core.num.U128.from_be_bytes da >>> 24#i32
      ⦃ x => x.val = (core.num.U128.from_be_bytes da).val / 2 ^ 24 ⦄ by
    step as ⟨x, hx, _⟩; rw [hx, Nat.shiftRight_eq_div_pow])
  have hdw : (sendOf rq pay).destination = natBytes 16 (core.num.U128.from_be_bytes da).val := by
    simp only [sendOf, RfcFormIpReading.ipSendOf, hdst, RfcFormIpReading.ipAddrOf, ipWire_eq_wire]
    exact (u128_from_be_bytes_wire da).symm
  have hlt := u128_lt (core.num.U128.from_be_bytes da)
  unfold initialization6 Initialization6Send
  rw [hd24, bind_ok, hdw, solicitedNode6_natBytes _ hlt, allRouters6_natBytes _ hlt, hinit, hproto, hhop]
  simp only [sendOf, RfcFormIpReading.ipSendOf]
  have hp : decide (rq.protocol = fictionet_proto_ip.ipv6.ICMPV6) = (rq.protocol.val == 58) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    unfold fictionet_proto_ip.ipv6.ICMPV6
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq h
  have hs : decide (d24 = SOLICITED_NODE_PREFIX) =
      decide ((core.num.U128.from_be_bytes da).val / 2 ^ 24 = SOLICITED_NODE_PREFIX.val) := by
    rw [← hd24v]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
  have ha : decide (core.num.U128.from_be_bytes da = ALL_ROUTERS6) =
      decide ((core.num.U128.from_be_bytes da).val = ALL_ROUTERS6.val) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
  cases hh : rq.hop_limit with
  | none => simp [hp]
  | some h =>
    simp only [hp, hs, ha, Option.map_some]
    split
    · simp only [bind_ok]; rfl
    · rename_i hne
      have hb : (some h.val == some 255) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
        intro e; exact hne (UScalar.eq_of_val_eq e)
      simp only [bind_ok, Bool.and_false, Bool.false_and]
      simp [hb]

/-- When `ipv4.write` succeeds on `out` with `DF=1, ID=0` and the parameters of `rq`,
the resulting atomic datagram satisfies `Ipv4Built`. -/
private theorem ipv4_built_of_write (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (s d : Std.Array U8 4#usize)
    (out : Slice U8) (clockMs : Nat)
    (hsrc_eq : rq.source = .V4 s) (hdst_eq : rq.destination = .V4 d)
    (h20 : 20 ≤ out.length) (hmax : out.length ≤ 65535)
    (httl : (rq.hop_limit.getD c.hop_limit).val ≠ 0)
    (hsrc_ok : ((core.num.U32.from_be_bytes s).val / 2 ^ 24 = 0 ∧ rq.initializing = true ∧
        rq.protocol.val = 17 ∧ (core.num.U32.from_be_bytes s).val = 0 ∧
        (core.num.U32.from_be_bytes d).val = 4294967295) ∨
      ((core.num.U32.from_be_bytes s).val / 2 ^ 24 ≠ 0 ∧
        e4.any (fun e => e.address == core.num.U32.from_be_bytes s) = true))
    (hdst_nz : (core.num.U32.from_be_bytes d).val / 2 ^ 24 ≠ 0)
    (hdst_nlb : (core.num.U32.from_be_bytes d).val / 2 ^ 24 ≠ 127) :
    ∃ out' dg,
      fictionet_proto_ip.ipv4.write out
        { tos := rq.tos, identification := 0#u16, dont_fragment := true,
          ttl := rq.hop_limit.getD c.hop_limit, protocol := rq.protocol,
          source := core.num.U32.from_be_bytes s, destination := core.num.U32.from_be_bytes d } =
        ok (true, out') ∧
      out'.length = out.length ∧
      out'.val.drop 20 = out.val.drop 20 ∧
      Ipv4Encodes dg (wire out'.val) ∧
      dg.header.totalLength.toNat = out.length ∧
      dg.header.tos.toNat = rq.tos.val ∧
      Ipv4Atomic dg ∧
      Ipv4Built (hostOf c e4 e6 g4 g6) clockMs (sendOf rq (wire (out.val.drop 20))) dg := by
  let o : fictionet_proto_ip.ipv4.Outgoing :=
    { tos := rq.tos, identification := 0#u16, dont_fragment := true,
      ttl := rq.hop_limit.getD c.hop_limit, protocol := rq.protocol,
      source := core.num.U32.from_be_bytes s, destination := core.num.U32.from_be_bytes d }
  obtain ⟨⟨flag, out'⟩, hw, hspec⟩ := ok_of_spec (Ipv4Write.ipv4_header_write out o)
  have hflag : flag = true := by
    cases flag with
    | true => rfl
    | false => exact absurd ⟨h20, hmax⟩ hspec.2
  subst hflag
  obtain ⟨_, _, hlen', hdrop_w, dg, henc, _, htot, htos, _, _, hdf, hmf, hfo, httl', hproto,
    hsrc_n, hdst_n, hopts, hpay⟩ := hspec
  dsimp only [o] at hsrc_n hdst_n httl' htos hproto hdf
  have hdrop_u8 : out'.val.drop 20 = out.val.drop 20 := by
    obtain ⟨⟨fl2, o2⟩, hw2, hfl2, _, t1, t0, i1, i0, f1, f0, c0, c1, S, D, hval2, _, _, _, hS, hD, _⟩ :=
      ok_of_spec (Ipv4Write.write_spec out o h20 hmax)
    rw [hw] at hw2
    simp only [ok.injEq, Prod.mk.injEq] at hw2
    obtain ⟨_, rfl⟩ := hw2
    rw [hval2, List.drop_left' (by simp [Ipv4Encode.hdrList, hS, hD])]
  have he4_ok := hok.2.2.2.2.2.1
  set src32 := core.num.U32.from_be_bytes s
  set dst32 := core.num.U32.from_be_bytes d
  have hdg_src : dg.header.src = addr4 (wire s.val) := by
    rw [← u32_from_be_bytes_wire s, addr4_natBytes]
    exact BitVec.eq_of_toNat_eq hsrc_n
  have hdg_dst : dg.header.dst = addr4 (wire d.val) := by
    rw [← u32_from_be_bytes_wire d, addr4_natBytes]
    exact BitVec.eq_of_toNat_eq hdst_n
  have httl_eq : (rq.hop_limit.getD c.hop_limit).val =
      (rq.hop_limit.map (·.val)).getD (hostOf c e4 e6 g4 g6).defaultTtl := by
    cases rq.hop_limit <;> simp [hostOf, RfcFormIpReading.ipHostOf]
  have hmay : Ipv4HostMaySend (hostAddresses (hostOf c e4 e6 g4 g6)) rq.initializing
      true false dg := by
    refine ⟨by omega, ?_, ?_, ?_, fun h => Bool.noConfusion h⟩
    · rcases hsrc_ok with ⟨_, hinit, hudp, hs0, hdmax⟩ | ⟨hsnz, hheld⟩
      · right
        refine ⟨hinit, by rw [hsrc_n]; exact hs0, ?_, by rw [hproto]; exact hudp⟩
        unfold v4IsLimitedBroadcast
        rw [hdst_n, hdmax]; rfl
      · left
        have hheld' : ∃ e ∈ e4, e.address = src32 := by
          simpa [List.any_eq_true, beq_iff_eq] using hheld
        obtain ⟨e, he, haddr⟩ := hheld'
        obtain ⟨_, he0, he127, he224, _, henb⟩ := he4_ok e he
        have hloc : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 src32.val) = true := by
          rw [hostOf_local4]; simp only [List.any_eq_true, beq_iff_eq]
          exact ⟨e, he, by rw [haddr]⟩
        have hnb : (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 src32.val) = false := by
          rw [hostOf_broadcast4, List.any_eq_false]
          intro f hf
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and]
          intro hlt31 hnb_eq
          have hval_eq := natBytes4_inj src32.val (directed f).toNat (u32_lt _) (BitVec.isLt _) hnb_eq
          exact henb f hf hlt31 (by rw [haddr, hval_eq])
        have hnat_eq : natBytes 4 dg.header.src.toNat = natBytes 4 src32.val := by rw [hsrc_n]
        have hs224 : src32.val / 16777216 < 224 := by rw [← haddr]; exact he224
        refine ⟨by simp only [hostAddresses, hnat_eq, hloc], ?_, ?_, ?_, ?_⟩
        · unfold v4IsThisNetwork; rw [hsrc_n]; omega
        · unfold v4IsLimitedBroadcast; rw [hsrc_n]; omega
        · simp only [hostAddresses, hnat_eq, hnb]; decide
        · unfold v4IsMulticast; rw [hsrc_n]; omega
    · unfold v4IsThisNetwork; rw [hdst_n]; omega
    · intro _
      refine ⟨?_, ?_⟩
      · unfold v4IsLoopback
        rw [hsrc_n]
        rcases hsrc_ok with ⟨hs0, _⟩ | ⟨_, hheld⟩
        · omega
        · have hheld' : ∃ e ∈ e4, e.address = src32 := by
            simpa [List.any_eq_true, beq_iff_eq] using hheld
          obtain ⟨e, he, haddr⟩ := hheld'
          have h127 := (he4_ok e he).2.2.1
          rw [haddr] at h127; omega
      · unfold v4IsLoopback; rw [hdst_n]; omega
  obtain ⟨time, horig⟩ := originatedOptions_nil (addr4 (wire s.val)) clockMs
  have hbuilt : Ipv4Built (hostOf c e4 e6 g4 g6) clockMs (sendOf rq (wire (out.val.drop 20))) dg := by
    have hs_len : (wire s.val).length = 4 := by rw [wire_length]; exact s.property
    have hd_len : (wire d.val).length = 4 := by rw [wire_length]; exact d.property
    refine ⟨by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq],
      by simp [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf]; exact hs_len,
      by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf]; exact hd_len,
      by simp [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf]; exact hdg_src,
      by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf]; exact hdg_dst,
      by simp [sendOf, RfcFormIpReading.ipSendOf, hproto],
      by simp [sendOf, RfcFormIpReading.ipSendOf, htos],
      by simp [sendOf, RfcFormIpReading.ipSendOf, httl', httl_eq],
      fun _ => hdf, hmf, hfo,
      by simp [sendOf, RfcFormIpReading.ipSendOf, hpay, wire_eq],
      ⟨[], time, requestOptions4_nil,
        by simp [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf, hopts]; exact horig⟩,
      ⟨wire out'.val, henc⟩,
      by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq]; exact hmay⟩
  exact ⟨out', dg, hw, hlen', hdrop_u8, henc, htot, htos, ⟨hdf, hmf, hfo⟩, hbuilt⟩

/-- `ipv6::write` produces an `Ipv6Built` frame when the header checks pass. -/
private theorem ipv6_built_of_write (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (s d : Std.Array U8 16#usize)
    (nh : U128) (out : Slice U8)
    (hsrc_eq : rq.source = .V6 s) (hdst_eq : rq.destination = .V6 d)
    (h40 : 40 ≤ out.length) (hmax : out.length - 40 ≤ 65535)
    (hp0 : rq.protocol.val ≠ 0) (hp43 : rq.protocol.val ≠ 43) (hp44 : rq.protocol.val ≠ 44)
    (hp46 : rq.protocol.val ≠ 46) (hp50 : rq.protocol.val ≠ 50) (hp51 : rq.protocol.val ≠ 51)
    (hp59 : rq.protocol.val ≠ 59) (hp60 : rq.protocol.val ≠ 60)
    (hd0 : (core.num.U128.from_be_bytes d).val ≠ 0)
    (hd1 : (core.num.U128.from_be_bytes d).val ≠ 1)
    (hdmc : ¬ ((core.num.U128.from_be_bytes d).val / 2 ^ 120 = 255 ∧
      ((core.num.U128.from_be_bytes d).val / 2 ^ 112) % 16 = 0))
    (hs1 : (core.num.U128.from_be_bytes s).val ≠ 1)
    (hsmc : (core.num.U128.from_be_bytes s).val / 2 ^ 120 ≠ 255)
    (hs_ok : ((core.num.U128.from_be_bytes s).val = 0 ∧ Initialization6Send (sendOf rq []) = true) ∨
      ((core.num.U128.from_be_bytes s).val ≠ 0 ∧
        e6.any (fun e => e.address == core.num.U128.from_be_bytes s) = true)) :
    ∃ out',
      fictionet_proto_ip.ipv6.write out
        { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
          hop_limit := rq.hop_limit.getD c.hop_limit,
          source := core.num.U128.from_be_bytes s, destination := core.num.U128.from_be_bytes d } =
        ok (true, out') ∧
      out'.length = out.length ∧
      out'.val.drop 40 = out.val.drop 40 ∧
      source6 (wire out'.val) = wire s.val ∧
      destination6 (wire out'.val) = wire d.val ∧
      trafficClass6 (wire out'.val) = rq.tos.val ∧
      v6NextHeader (wire out'.val) = rq.protocol.val ∧
      Ipv6Built (hostOf c e4 e6 g4 g6) (sendOf rq (wire (out.val.drop 40)))
        ⟨natBytes 16 nh.val, wire out'.val, rq.tos.val⟩ := by
  let h : fictionet_proto_ip.ipv6.Outgoing :=
    { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
      hop_limit := rq.hop_limit.getD c.hop_limit,
      source := core.num.U128.from_be_bytes s, destination := core.num.U128.from_be_bytes d }
  obtain ⟨⟨flag, out'⟩, hw, hspec⟩ :=
    ok_of_spec (Ipv6Write.ipv6_header_write (protocolConfig6 (hostOf c e4 e6 g4 g6)) out h)
  have hflag : flag = true := by
    cases flag with
    | true => rfl
    | false => exact absurd ⟨h40, hmax, by simp [h]⟩ hspec.2
  subst hflag
  obtain ⟨_, _, _, hlen', hdrop_w, hv6, htc', hfl', hpl', hnh', hhl', hsrc', hdst', henc_fn⟩ := hspec
  dsimp only at hlen' hdrop_w hv6 htc' hfl' hpl' hnh' hhl' hsrc' hdst' henc_fn
  have hdrop_u8 : out'.val.drop 40 = out.val.drop 40 := by
    obtain ⟨⟨fl2, o2⟩, hw2, _, _, hval2⟩ := ok_of_spec (Ipv6Write.ipv6_write_ok out h h40 hmax (by simp [h]))
    rw [hw] at hw2
    simp only [ok.injEq, Prod.mk.injEq] at hw2
    obtain ⟨_, rfl⟩ := hw2
    have hpre : (Wire.beBytes 4
        (1610612736 + h.traffic_class.val * 2 ^ 20 + h.flow_label.val) ++
        Wire.beBytes 2 (out.length - 40) ++ [h.next_header, h.hop_limit] ++
        Wire.beBytes 16 h.source.val ++ Wire.beBytes 16 h.destination.val).length = 40 := by
      simp [Wire.length_beBytes]
    have hval2' : out'.val =
        (Wire.beBytes 4 (1610612736 + h.traffic_class.val * 2 ^ 20 + h.flow_label.val) ++
        Wire.beBytes 2 (out.length - 40) ++ [h.next_header, h.hop_limit] ++
        Wire.beBytes 16 h.source.val ++ Wire.beBytes 16 h.destination.val) ++ out.val.drop 40 := by
      simpa [List.append_assoc] using hval2
    rw [hval2', List.drop_left' hpre]
  have hrec : h.next_header.val = nhIcmpv6 ∨ (protocolConfig6 (hostOf c e4 e6 g4 g6)).recognizesUpper h.next_header.val = true := by
    by_cases h58 : rq.protocol.val = 58
    · exact Or.inl h58
    · right; simp [protocolConfig6, hostOf, RfcFormIpReading.ipHostOf, h, h58, hp50, hp51]
  obtain ⟨pk, henc, pktc, _, _, _, pkhl, pksrc, pkdst, pkexts, pktail, pkbody⟩ :=
    henc_fn hrec hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60
  dsimp only [h] at pksrc pkdst pktc pkhl pktail
  set src128 := core.num.U128.from_be_bytes s
  set dst128 := core.num.U128.from_be_bytes d
  have hpk_src : pk.header.src = addr6 (wire s.val) := by
    rw [← u128_from_be_bytes_wire s, addr6_natBytes]
    exact BitVec.eq_of_toNat_eq pksrc
  have hpk_dst : pk.header.dst = addr6 (wire d.val) := by
    rw [← u128_from_be_bytes_wire d, addr6_natBytes]
    exact BitVec.eq_of_toNat_eq pkdst
  have hhl_eq : (rq.hop_limit.getD c.hop_limit).val =
      (rq.hop_limit.map (·.val)).getD (hostOf c e4 e6 g4 g6).defaultHopLimit := by
    cases rq.hop_limit <;> simp [hostOf, RfcFormIpReading.ipHostOf]
  have hmay : Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk.header := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rcases hs_ok with ⟨hs0, _⟩ | ⟨_, hheld⟩
      · exact Or.inr (Or.inl (by rw [pksrc, hs0]; rfl))
      · left
        simp only [nodeAddresses, hostOf_own6, List.any_eq_true, beq_iff_eq] at hheld ⊢
        obtain ⟨e, he, haddr⟩ := hheld
        exact ⟨e, he, by rw [pksrc, haddr]⟩
    · simp only [v6IsMulticast, pksrc, decide_eq_false_iff_not]; exact hsmc
    · simp only [v6Unspecified, pkdst]; exact hd0
    · simp only [v6IsMulticast, v6MulticastScope, pkdst, decide_eq_true_eq]
      exact hdmc
    · intro _; simp only [v6Loopback, pksrc, pkdst]; exact ⟨hs1, hd1⟩
  have hunspec : unspecified6 (wire s.val) = true →
      Initialization6Send (sendOf rq (wire (out.val.drop 40))) = true := by
    intro hu
    have hzero : src128.val = 0 := by
      have h1 : natBytes 16 src128.val = wire s.val := u128_from_be_bytes_wire s
      rw [← h1] at hu
      simp only [unspecified6, List.all_eq_true, beq_iff_eq] at hu
      have hall0 : natBytes 16 src128.val = natBytes 16 0 := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        have hmem : (natBytes 16 src128.val)[i] ∈ natBytes 16 src128.val := List.getElem_mem hi1
        have hbi := hu _ hmem
        have hz : (natBytes 16 0)[i] = 0 := by
          simp only [natBytes, List.getElem_map, List.getElem_range]
          simp
        exact hbi.trans hz.symm
      exact natBytes16_inj src128.val 0 (u128_lt _) (by norm_num) hall0
    rcases hs_ok with ⟨_, hinit⟩ | ⟨hnz, _⟩
    · rw [init6_payload rq _ []]; exact hinit
    · exact absurd hzero hnz
  have hsrc6_eq : source6 (wire out'.val) = wire s.val := by
    unfold source6 slice
    have hl : (((wire out'.val).drop 8).take 16).length = 16 := by
      simp only [List.length_take, List.length_drop, wire_length]
      have : out'.val.length = out.length := hlen'
      omega
    have hbe : beNat (((wire out'.val).drop 8).take 16) 0 16 = src128.val := by
      have : beNat (wire out'.val) 8 16 = src128.val := by
        change v6Src (List.map (fun x : U8 => UInt8.ofBitVec x.bv) out'.val) = h.source.val
        exact hsrc'
      rw [← this]
      unfold beNat
      apply List.foldl_ext
      intro acc k hk
      have hk' : k < 16 := List.mem_range.mp hk
      simp [byteAt, List.getElem?_drop, hk']
    rw [← beNat_of_wire_length (((wire out'.val).drop 8).take 16) 16 hl, hbe, u128_from_be_bytes_wire]
  have hdst6_eq : destination6 (wire out'.val) = wire d.val := by
    unfold destination6 slice
    have hl : (((wire out'.val).drop 24).take 16).length = 16 := by
      simp only [List.length_take, List.length_drop, wire_length]
      have : out'.val.length = out.length := hlen'
      omega
    have hbe : beNat (((wire out'.val).drop 24).take 16) 0 16 = dst128.val := by
      have : beNat (wire out'.val) 24 16 = dst128.val := by
        change v6Dst (List.map (fun x : U8 => UInt8.ofBitVec x.bv) out'.val) = h.destination.val
        exact hdst'
      rw [← this]
      unfold beNat
      apply List.foldl_ext
      intro acc k hk
      have hk' : k < 16 := List.mem_range.mp hk
      simp [byteAt, List.getElem?_drop, hk']
    rw [← beNat_of_wire_length (((wire out'.val).drop 24).take 16) 16 hl, hbe, u128_from_be_bytes_wire]
  have htc6_eq : trafficClass6 (wire out'.val) = rq.tos.val := by
    have h1 : v6TrafficClass (wire out'.val) = rq.tos.val := by
      change v6TrafficClass (List.map (fun x : U8 => UInt8.ofBitVec x.bv) out'.val) = h.traffic_class.val
      exact htc'
    unfold trafficClass6
    unfold v6TrafficClass at h1
    rw [Ipv6Write.be16_eq, Nat.zero_add] at h1
    have hb0 := Ipv6Write.byteAt_lt (wire out'.val) 0
    have hb1 := Ipv6Write.byteAt_lt (wire out'.val) 1
    omega
  have hnh6_eq : v6NextHeader (wire out'.val) = rq.protocol.val := by
    change v6NextHeader (List.map (fun x : U8 => UInt8.ofBitVec x.bv) out'.val) = h.next_header.val
    exact hnh'
  have hbuilt : Ipv6Built (hostOf c e4 e6 g4 g6) (sendOf rq (wire (out.val.drop 40)))
      ⟨natBytes 16 nh.val, wire out'.val, rq.tos.val⟩ := by
    have hs_len : (wire s.val).length = 16 := by rw [wire_length]; exact s.property
    have hd_len : (wire d.val).length = 16 := by rw [wire_length]; exact d.property
    refine ⟨by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq],
      by simp [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf]; exact hs_len,
      by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf]; exact hd_len,
      by simp [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf]; exact hunspec,
      pk, 40, henc, hmay, by simp [sendOf, RfcFormIpReading.ipSendOf, pktail],
      by simp [sendOf, RfcFormIpReading.ipSendOf, slice],
      fun _ => ⟨pkexts, rfl⟩,
      by simp [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf]; exact hpk_src,
      by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf]; exact hpk_dst,
      by simp [sendOf, RfcFormIpReading.ipSendOf, pktc],
      by simp [sendOf, RfcFormIpReading.ipSendOf, pkhl, hhl_eq],
      by simp [sendOf, RfcFormIpReading.ipSendOf, pkbody, wire_eq],
      by simp [sendOf, RfcFormIpReading.ipSendOf]⟩
  exact ⟨out', hw, hlen', hdrop_u8, hsrc6_eq, hdst6_eq, htc6_eq, hnh6_eq, hbuilt⟩

/-- No IPv6 packet with `Ipv6Encodes` can have an extension header, No Next Header,
or IPsec protocol as its `.upper` tail, and the upper-layer offset is at least `pos`. -/
private theorem walkChain_upper_props (cfg : Ipv6Config) (pl base : Nat) :
    ∀ (n : Nat) (l : Bytes), l.length ≤ n →
      ∀ (nh nhPos : Nat) (fromH : Bool) (pos u off : Nat),
      (walkChain cfg pl nh nhPos fromH pos l base).result = .ok (.upper u off) →
      pos ≤ off ∧ u ≠ 0 ∧ u ≠ 43 ∧ u ≠ 44 ∧ u ≠ 50 ∧ u ≠ 51 ∧ u ≠ 59 ∧ u ≠ 60 := by
  intro n
  induction n with
  | zero =>
    intro l hlen nh nhPos fromH pos u off hw
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    unfold walkChain at hw
    by_cases h59 : nh = nhNoNext
    · simp only [h59, ↓reduceIte] at hw; cases hw
    simp only [h59, ↓reduceIte] at hw
    by_cases hmis : nh = nhHopByHop ∧ ¬ fromH = true
    · simp only [hmis, ↓reduceIte] at hw; cases hw
    simp only [hmis, ↓reduceIte] at hw
    by_cases hext : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
    · simp only [hext, ↓reduceIte, List.length_nil, show (0 : Nat) < 2 by omega] at hw; cases hw
    simp only [hext, ↓reduceIte] at hw
    by_cases hfrag : nh = nhFragment
    · simp only [hfrag, ↓reduceIte, List.length_nil, show (0 : Nat) < 8 by omega] at hw
      split_ifs at hw
    simp only [hfrag, ↓reduceIte] at hw
    by_cases hah : nh = nhAuth
    · simp only [hah, ↓reduceIte] at hw
      split_ifs at hw; cases hw
    simp only [hah, ↓reduceIte] at hw
    by_cases hesp : nh = 50
    · simp only [hesp, ↓reduceIte] at hw
      split_ifs at hw; cases hw
    simp only [hesp, ↓reduceIte] at hw
    split_ifs at hw
    · simp only [Except.ok.injEq, Ipv6Tail.upper.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      refine ⟨le_refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp_all [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth]
  | succ n ih =>
    intro l hlen nh nhPos fromH pos u off hw
    unfold walkChain at hw
    by_cases h59 : nh = nhNoNext
    · simp only [h59, ↓reduceIte] at hw; cases hw
    simp only [h59, ↓reduceIte] at hw
    by_cases hmis : nh = nhHopByHop ∧ ¬ fromH = true
    · simp only [hmis, ↓reduceIte] at hw; cases hw
    simp only [hmis, ↓reduceIte] at hw
    by_cases hext : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
    · simp only [hext, ↓reduceIte] at hw
      by_cases hlt2 : l.length < 2
      · simp only [hlt2, ↓reduceIte] at hw; cases hw
      simp only [hlt2, ↓reduceIte] at hw
      by_cases hsz : 8 + 8 * byteAt l 1 ≤ l.length
      · simp only [hsz, ↓reduceDIte] at hw
        by_cases hrt : nh = nhRouting
        · simp only [hrt, ↓reduceIte] at hw
          split_ifs at hw
          have hrec := ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
            (byteAt l 0) pos false (pos + (8 + 8 * byteAt l 1)) u off hw
          omega
        · simp only [hrt, ↓reduceIte] at hw
          cases hwo : (walkOptions cfg (decide (nh = nhHopByHop)) pos base (pos + 2)
              (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
          | some e => simp only [hwo] at hw; cases hw
          | none =>
            simp only [hwo] at hw
            have hrec := ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
              (byteAt l 0) pos false (pos + (8 + 8 * byteAt l 1)) u off hw
            omega
      · simp only [hsz, ↓reduceDIte] at hw; cases hw
    simp only [hext, ↓reduceIte] at hw
    by_cases hfrag : nh = nhFragment
    · simp only [hfrag, ↓reduceIte] at hw
      by_cases hpl : pl > 65535
      · simp only [hpl, ↓reduceIte] at hw; cases hw
      simp only [hpl, ↓reduceIte] at hw
      by_cases hlt8 : l.length < 8
      · simp only [hlt8, ↓reduceDIte] at hw; cases hw
      simp only [hlt8, ↓reduceDIte] at hw
      by_cases hf1 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
      · simp only [hf1] at hw; cases hw
      simp only [hf1, ↓reduceIte] at hw
      by_cases hf2 : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
      · simp only [hf2] at hw
        have hrec := ih (l.drop 8) (by simp [List.length_drop]; omega)
          (byteAt l 0) pos false (pos + 8) u off hw
        omega
      · simp only [hf2, ↓reduceIte] at hw
        by_cases herrs :
            ((if be16 l 2 % 2 = 1 ∧ (l.length - 8) % 8 ≠ 0 then [Ipv6Error.fragmentMisaligned] else []) ++
              if (pos - 40) + 8 * (be16 l 2 / 8) + (l.length - 8) > 65535 then
                [Ipv6Error.fragmentTooLong (pos + 2)]
              else []) = []
        · simp only [herrs, ↓reduceIte] at hw; cases hw
        · simp only [herrs, ↓reduceIte] at hw; cases hw
    simp only [hfrag, ↓reduceIte] at hw
    by_cases hah : nh = nhAuth
    · simp only [hah, ↓reduceIte] at hw
      split_ifs at hw; cases hw
    simp only [hah, ↓reduceIte] at hw
    by_cases hesp : nh = 50
    · simp only [hesp, ↓reduceIte] at hw
      split_ifs at hw; cases hw
    simp only [hesp, ↓reduceIte] at hw
    split_ifs at hw
    · simp only [Except.ok.injEq, Ipv6Tail.upper.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      refine ⟨le_refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp_all [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth]

private theorem ipv6_encodes_tail_props (cfg : Ipv6Config) (pk : Ipv6Packet) (b : Bytes) (u off : Nat)
    (henc : Ipv6Encodes cfg pk b) (htail : pk.tail = .upper u off) :
    40 ≤ off ∧ u ≠ 0 ∧ u ≠ 43 ∧ u ≠ 44 ∧ u ≠ 50 ∧ u ≠ 51 ∧ u ≠ 59 ∧ u ≠ 60 := by
  have hmean := henc.2.2.1
  unfold ipv6Meaning at hmean
  by_cases hcond : b.length ≥ 40 ∧ b.length ≥ 40 + v6PacketPayloadLength b ∧ v6Version b = 6
  · simp only [hcond, and_self, ↓reduceIte] at hmean
    cases hw : (ipv6Walk cfg b).result with
    | error e => simp [hw] at hmean
    | ok t =>
      simp only [hw, Option.some.injEq] at hmean
      have ht : t = .upper u off := by rw [← htail, ← hmean]
      subst ht
      unfold ipv6Walk at hw
      split_ifs at hw
      · cases hstop : (walkOptions cfg true 40 0 42 (slice b 42 (6 + 8 * byteAt b 41))).stop <;>
          simp only [hstop] at hw <;> cases hw
      · exact walkChain_upper_props cfg _ _ _ _ (le_refl _) _ _ _ _ _ _ hw
  · simp [hcond] at hmean

private theorem chainHasFragment_nonext (nh : Nat) (b : Bytes)
    (n0 : nh ≠ 0) (n43 : nh ≠ 43) (n44 : nh ≠ 44) (n51 : nh ≠ 51) (n60 : nh ≠ 60) :
    chainHasFragment nh b = false := by
  unfold chainHasFragment
  simp [nhFragment, nhHopByHop, nhRouting, nhDestination, nhAuth, n0, n43, n44, n51, n60]

/-! ## `wrap` helpers for IPv4 (with `cache_hop4` & optional redirect eviction) and IPv6 -/

private theorem wrap4_no_routes {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (sa da : Std.Array U8 4#usize) (now : U64) (out out' : Slice U8)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hsrc_eq : rq.source = .V4 sa) (hdst_eq : rq.destination = .V4 da)
    (hsrc_ok : ((core.num.U32.from_be_bytes sa).val / 2 ^ 24 = 0 ∧ rq.initializing = true ∧
        rq.protocol.val = 17 ∧ (core.num.U32.from_be_bytes sa).val = 0 ∧
        (core.num.U32.from_be_bytes da).val = 4294967295) ∨
      ((core.num.U32.from_be_bytes sa).val / 2 ^ 24 ≠ 0 ∧
        e4.any (fun e => e.address == core.num.U32.from_be_bytes sa) = true))
    (_hdst_nz : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0)
    (hw : fictionet_proto_ip.ipv4.write out
        { tos := rq.tos, identification := 0#u16,
          dont_fragment := true, ttl := rq.hop_limit.getD c.hop_limit,
          protocol := rq.protocol, source := core.num.U32.from_be_bytes sa,
          destination := core.num.U32.from_be_bytes da } = ok (true, out'))
    (hdf : ∀ t : U64, t.val = max (min now.val (U64.max - 1)) s.host.now.val →
      Host.dont_fragment4 mem { s.host with now := t } (core.num.U32.from_be_bytes da) = ok true) :
    ∃ host_new : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe,
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem s now rq out =
        ok ({ s with host := host_new }, out') ∧
      host_new.routes4_len = s.host.routes4_len ∧
      host_new.routes6_len = s.host.routes6_len ∧
      host_new.config = s.host.config ∧
      host_new.payload_max = s.host.payload_max ∧ host_new.pmtu6 = s.host.pmtu6 ∧
      host_new.link_mtu6 = s.host.link_mtu6 ∧
      host_new.pmtu4 = s.host.pmtu4 ∧ host_new.acquiring4 = s.host.acquiring4 ∧
      host_new.v4 = s.host.v4 ∧ host_new.v4_len = s.host.v4_len ∧
      host_new.v6 = s.host.v6 ∧ host_new.v6_len = s.host.v6_len ∧
      host_new.groups4 = s.host.groups4 ∧ host_new.groups4_len = s.host.groups4_len ∧
      host_new.groups6 = s.host.groups6 ∧ host_new.groups6_len = s.host.groups6_len ∧
      host_new.last6 = s.host.last6 ∧ host_new.icmp = s.host.icmp ∧
      host_new.limit = s.host.limit ∧ host_new.limit4 = s.host.limit4 ∧
      host_new.now.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
      (∀ d' nh', host_new.last4 = (d', some nh') →
        host_new.redirect4_set = false ∧
        ∀ src' tos', src'.val / 2 ^ 24 ≠ 0 → e4.any (fun e => decide (e.address = src')) = true →
          hop4For c e4 none src' d' tos' = some nh') ∧
      (host_new.redirect4_set = true → host_new.last4 = (0#u32, none)) ∧
      (∀ d' nh', host_new.last4 = (d', some nh') →
        e4.any (fun e => decide (e.address = host_new.last4_source)) = true) ∧
      (redirOf host_new = redirOf s.host ∨
        (∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
          redirOf host_new = none ∧ q.owed = [] ∧
          ¬ (rs = core.num.U32.from_be_bytes sa ∧ rd = core.num.U32.from_be_bytes da ∧ rt = rq.tos))) ∧
      host_new =
        { s.host with
          now := host_new.now, last4 := host_new.last4, last4_source := host_new.last4_source,
          last4_until := host_new.last4_until, redirect4_set := host_new.redirect4_set } := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hcfg := hinv.cfgEq
  set src32 := core.num.U32.from_be_bytes sa
  set dst32 := core.num.U32.from_be_bytes da
  let eff : U64 := if ipCallNow now > s.host.now then ipCallNow now else s.host.now
  have heff_ok : (if ipCallNow now > s.host.now then ok (ipCallNow now) else ok s.host.now) = ok eff := by
    dsimp only [eff]; split_ifs <;> rfl
  have heff_ge : eff.val = max (min now.val (U64.max - 1)) s.host.now.val := callEff_val now s.host.now
  let hBase : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { s.host with config := s.host.config, now := eff }
  have hstep0 : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
      mem s now rq out = (do
        let host ←
          if (s.host.last4.1 != dst32) = true then
            Host.cache_hop4 mem hBase src32 dst32 rq.tos
          else ok hBase
        let (host1, ident, df, _, _) ← (do
          let df ← Host.dont_fragment4 mem host dst32
          let (h, i2) ←
            if df = true then ok (host, 0#u16)
            else do
              let i3 ← lift (core.num.U32.wrapping_add host.identification 1#u32)
              let i4 ← lift (UScalar.cast .U16 host.identification)
              ok ({ host with identification := i3 }, i4)
          ok (h, i2, df, false, 0#u16))
        let (_, out1) ←
          fictionet_proto_ip.ipv4.write out
            { tos := rq.tos, identification := ident,
              dont_fragment := df, ttl := rq.hop_limit.getD c.hop_limit,
              protocol := rq.protocol, source := src32, destination := dst32 }
        ok ({ s with host := host1 }, out1)) := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap Ip.wrap_packet
    rw [ip_call_time_eq, bind_ok, heff_ok, bind_ok]
    cases hhl : rq.hop_limit with
    | none =>
      simp only [bind_ok, hsrc_eq, hdst_eq, lift, Option.getD_none, hBase, src32, dst32]
      have hhl_eq : s.host.config.hop_limit = c.hop_limit := by rw [hcfg]
      rw [hhl_eq]
      rcases s.host.last4 with ⟨a, b⟩
      rfl
    | some h =>
      simp only [bind_ok, hsrc_eq, hdst_eq, lift, Option.getD_some, hBase, src32, dst32]
      rcases s.host.last4 with ⟨a, b⟩
      rfl
  have hdfBase : Host.dont_fragment4 mem hBase dst32 = ok true := hdf eff heff_ge
  have hpost : ∀ host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe,
      Host.dont_fragment4 mem host dst32 = ok true →
      (do
        let (host1, ident, df, _, _) ← (do
          let df ← Host.dont_fragment4 mem host dst32
          let (h, i2) ←
            if df = true then ok (host, 0#u16)
            else do
              let i3 ← lift (core.num.U32.wrapping_add host.identification 1#u32)
              let i4 ← lift (UScalar.cast .U16 host.identification)
              ok ({ host with identification := i3 }, i4)
          ok (h, i2, df, false, 0#u16))
        let (_, out1) ←
          fictionet_proto_ip.ipv4.write out
            { tos := rq.tos, identification := ident,
              dont_fragment := df, ttl := rq.hop_limit.getD c.hop_limit,
              protocol := rq.protocol, source := src32, destination := dst32 }
        ok ({ s with host := host1 }, out1)) = ok ({ s with host := host }, out') := by
    intro host hd
    have hX : (do
        let df ← Host.dont_fragment4 mem host dst32
        let (h, i2) ←
          if df = true then ok (host, 0#u16)
          else do
            let i3 ← lift (core.num.U32.wrapping_add host.identification 1#u32)
            let i4 ← lift (UScalar.cast .U16 host.identification)
            ok ({ host with identification := i3 }, i4)
        ok (h, i2, df, false, 0#u16)) = ok (host, 0#u16, true, false, 0#u16) := by
      simp only [hd, bind_ok, ↓reduceIte]
      rfl
    rw [hX]
    generalize hz : (0#u16 : U16) = z at hw ⊢
    simp only [bind_ok, bind_tc_ok]
    show (fictionet_proto_ip.ipv4.write out
      { tos := rq.tos, identification := z, dont_fragment := true,
        ttl := rq.hop_limit.getD c.hop_limit, protocol := rq.protocol,
        source := src32, destination := dst32 } >>= fun (_, out1) =>
          ok (({ s with host := host } : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe), out1)) = _
    rw [hw, bind_tc_ok]
  by_cases hne_l : (s.host.last4.1 != dst32) = true
  · -- `cache_hop4` runs on `hBase`
    let bNew : Bool :=
      if s.host.redirect4_set then
        if s.host.icmp.len = 0#usize then
          if ((s.host.redirect4_src = src32) && (s.host.redirect4_dst = dst32)) &&
              (s.host.redirect4_tos = rq.tos)
          then true else false
        else true
      else false
    have hbNew_step :
        (if hBase.redirect4_set then do
          let b1 ←
            if hBase.icmp.len = 0#usize then
              if ((hBase.redirect4_src = src32) && (hBase.redirect4_dst = dst32)) &&
                  (hBase.redirect4_tos = rq.tos)
              then ok hBase.redirect4_set else ok false
            else ok hBase.redirect4_set
          ok (hBase.icmp, b1)
         else ok (hBase.icmp, hBase.redirect4_set)) = ok (s.host.icmp, bNew) := by
      dsimp only [bNew, hBase]
      cases hset : s.host.redirect4_set with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        by_cases hlen0 : s.host.icmp.len = 0#usize
        · simp only [hlen0, ↓reduceIte]
          split_ifs <;> simp
        · simp [hlen0]
    obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show src32 >>> 24#i32 ⦃ r => r.val = src32.val / 2 ^ 24 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    obtain ⟨s16, hs16, _⟩ := ok_of_spec (show src32 >>> 16#i32 ⦃ r => r.val = src32.val / 2 ^ 16 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    have hredir_rel :
        (bNew = s.host.redirect4_set) ∨
        (s.host.redirect4_set = true ∧ bNew = false ∧ q.owed = [] ∧
          ¬ (s.host.redirect4_src = src32 ∧ s.host.redirect4_dst = dst32 ∧ s.host.redirect4_tos = rq.tos)) := by
      dsimp only [bNew]
      cases hset : s.host.redirect4_set with
      | false => exact Or.inl rfl
      | true =>
        simp only [↓reduceIte]
        by_cases hlen0 : s.host.icmp.len = 0#usize
        · simp only [hlen0, ↓reduceIte]
          by_cases hm : (((s.host.redirect4_src = src32) && (s.host.redirect4_dst = dst32)) &&
              (s.host.redirect4_tos = rq.tos)) = true
          · simp [hm]
          · right
            have hqlen : q.owed.length = s.host.icmp.len.val := hinv.owed.2.2.2.2.2.1
            have hqz : q.owed = [] := List.eq_nil_of_length_eq_zero (by rw [hqlen, hlen0]; rfl)
            refine ⟨trivial, by simp [hm], hqz, ?_⟩
            rintro ⟨h1, h2, h3⟩; apply hm; simp [h1, h2, h3]
        · simp [hlen0]
    let cond : Bool :=
      ((((s.host.v4_len = 1#usize) && (¬ bNew)) && (s.host.routes4_len = 0#usize)) &&
        (s24 != 0#u32)) && (s16 != 43518#u32)
    by_cases hcond : cond = true
    · -- `cache_hop4` populates `last4 := (dst32, o)` with `bNew = false`, `v4_len = 1`, `src32 / 2^24 ≠ 0`
      have hcond' := hcond
      simp only [cond, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond'
      obtain ⟨⟨⟨⟨hv4_1, hbNew_f⟩, _⟩, hs24_ne⟩, _⟩ := hcond'
      have hbNew_eq : bNew = false := Bool.eq_false_iff.mpr (by simpa using hbNew_f)
      have hs4pos : 0 < s4.length := by
        have := hs4le; rw [hv4_1] at this; exact this
      obtain ⟨c0, hc0, hc0v⟩ := ok_of_spec (Slice.index_usize_spec s4 0#usize hs4pos)
      let hMid : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
        { hBase with last4_source := c0.address, icmp := s.host.icmp, redirect4_set := bNew }
      obtain ⟨o1, ho1, ho1v⟩ :=
        ok_of_spec (next_hop4_for_at_spec mem hMid s4 hs4 hs4le hinv.defaults.2.1 src32 dst32 rq.tos eff)
      have hredir_mid : redirOf hMid = none := by simp [redirOf, hMid, hbNew_eq]
      rw [hredir_mid, show hMid.config = c from hcfg, show s4.val.take hMid.v4_len.val = e4 from hs4eq] at ho1v
      let host_new : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
        { hBase with last4 := (dst32, o1), last4_source := c0.address, icmp := s.host.icmp,
                     last4_until := core.num.U64.MAX, redirect4_set := bNew }
      have hcache_ok : Host.cache_hop4 mem hBase src32 dst32 rq.tos = ok host_new := by
        unfold Host.cache_hop4
        rw [hbNew_step, bind_ok]
        change (src32 >>> 24#i32 >>= fun i1 => src32 >>> 16#i32 >>= fun i2 =>
          if (((((hBase.v4_len = 1#usize) && !bNew) && (hBase.routes4_len = 0#usize)) &&
            (i1 != 0#u32)) && (i2 != 43518#u32)) = true then
            mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref hBase.v4 >>= fun sl =>
            Slice.index_usize sl 0#usize >>= fun cc =>
            Host.next_hop4_for_at mem
              { hBase with last4_source := cc.address, icmp := s.host.icmp, redirect4_set := bNew }
              src32 dst32 rq.tos hBase.now >>= fun o =>
              ok { hBase with last4 := (dst32, o), last4_source := cc.address, icmp := s.host.icmp,
                              last4_until := core.num.U64.MAX, redirect4_set := bNew }
          else
            ok { hBase with last4 := (0#u32, none), icmp := s.host.icmp,
                            last4_until := core.num.U64.MAX, redirect4_set := bNew }) = _
        rw [hs24, bind_tc_ok, hs16, bind_tc_ok]
        have hcond_eq : (((((hBase.v4_len = 1#usize) && !bNew) && (hBase.routes4_len = 0#usize)) &&
            (s24 != 0#u32)) && (s16 != 43518#u32)) = true := by
          simpa [cond, hBase, Bool.not_eq_true'] using hcond
        rw [hcond_eq]; simp only [↓reduceIte]
        have hs4' : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref hBase.v4 = ok s4 := hs4
        rw [hs4', bind_tc_ok, hc0, bind_tc_ok, ho1, bind_tc_ok]
      -- Since `v4_len = 1` and `src32 / 2^24 ≠ 0`, `e4 = [e0]` with `e0.address = src32`!
      have he4_len : e4.length = 1 := by
        rw [← hs4eq, List.length_take, hv4_1]
        have h1 : (1#usize : Usize).val = 1 := rfl
        have hs4le' : 1 ≤ s4.val.length := by
          have := hs4le; rw [hv4_1, h1] at this; exact this
        rw [h1]; omega
      have hsrc_nz : src32.val / 2 ^ 24 ≠ 0 := fun e =>
        hs24_ne (UScalar.eq_of_val_eq (by rw [hs24v, e]; rfl))
      have hsrc_held : e4.any (fun e => e.address == src32) = true := by
        rcases hsrc_ok with ⟨hz, _⟩ | ⟨_, hh⟩
        · exact absurd hz hsrc_nz
        · exact hh
      refine ⟨host_new, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, heff_ge,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [hstep0, hne_l]; simp only [↓reduceIte]; rw [hcache_ok, bind_ok]
        exact hpost host_new hdfBase
      · intro d' nh' heq'
        injection heq' with hd' hnh'
        subst hd'; rw [ho1v] at hnh'
        refine ⟨hbNew_eq, fun src' tos' _ hheld' => ?_⟩
        -- Because `e4.length = 1`, both `src32` and `src'` equal the unique element's address!
        cases he4 : e4 with
        | nil => rw [he4] at he4_len; simp at he4_len
        | cons e0 rest =>
          have hrest : rest = [] := by rw [he4] at he4_len; simpa using he4_len
          subst hrest
          rw [he4] at hsrc_held hheld' hnh'
          simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq, decide_eq_true_eq] at hsrc_held hheld'
          have hseq : src' = src32 := hheld'.symm.trans hsrc_held
          subst hseq
          -- `hop4For c e4 none` does not depend on `tos`!
          simpa [hop4For] using hnh'
      · intro ht; rw [show host_new.redirect4_set = false from hbNew_eq] at ht; cases ht
      · intro _ _ _
        have he0 : e4 = [c0] := by
          rw [← hs4eq, hv4_1]
          cases hs4v : s4.val with
          | nil => simp [Slice.length, hs4v] at hs4pos
          | cons x rest =>
            have : x = c0 := by
              have := hc0v; simp only [hs4v] at this; rw [this]; rfl
            simp [this]
        rw [he0]; simp; rfl
      · rcases hredir_rel with hsame | ⟨hset, hbf, hqz, hnm⟩
        · left; simp [redirOf, host_new, hBase, hsame]
        · right
          exact ⟨s.host.redirect4_src, s.host.redirect4_dst, s.host.redirect4_tos, s.host.redirect4_gw,
            by simp [redirOf, hset], by simp [redirOf, host_new, hbf], hqz, hnm⟩
      · rfl
    · -- `cache_hop4` takes the `else` branch: `last4 := (0#u32, none)`
      let host_new : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
        { hBase with last4 := (0#u32, none), icmp := s.host.icmp,
                     last4_until := core.num.U64.MAX, redirect4_set := bNew }
      have hcache_ok : Host.cache_hop4 mem hBase src32 dst32 rq.tos = ok host_new := by
        unfold Host.cache_hop4
        rw [hbNew_step, bind_ok]
        change (src32 >>> 24#i32 >>= fun i1 => src32 >>> 16#i32 >>= fun i2 =>
          if (((((hBase.v4_len = 1#usize) && !bNew) && (hBase.routes4_len = 0#usize)) &&
            (i1 != 0#u32)) && (i2 != 43518#u32)) = true then _ else ok host_new) = ok host_new
        rw [hs24, bind_tc_ok, hs16, bind_tc_ok]
        have hcond_f : (((((hBase.v4_len = 1#usize) && !bNew) && (hBase.routes4_len = 0#usize)) &&
            (s24 != 0#u32)) && (s16 != 43518#u32)) = false := by
          have : cond = false := Bool.eq_false_iff.mpr hcond
          simpa [cond, hBase, Bool.not_eq_true'] using this
        rw [hcond_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨host_new, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, heff_ge,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [hstep0, hne_l]; simp only [↓reduceIte]; rw [hcache_ok, bind_ok]
        exact hpost host_new hdfBase
      · intro d' nh' heq'; cases heq'
      · intro _; rfl
      · intro d' nh' heq'; cases heq'
      · rcases hredir_rel with hsame | ⟨hset, hbf, hqz, hnm⟩
        · left; simp [redirOf, host_new, hBase, hsame]
        · right
          exact ⟨s.host.redirect4_src, s.host.redirect4_dst, s.host.redirect4_tos, s.host.redirect4_gw,
            by simp [redirOf, hset], by simp [redirOf, host_new, hbf], hqz, hnm⟩
      · rfl
  · -- `last4.1 == dst32`: `cache_hop4` does not run (`host_new = hBase`)
    refine ⟨hBase, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, heff_ge,
      hinv.last4, hinv.last4Redir, hinv.last4Source, Or.inl rfl, rfl⟩
    rw [hstep0, ite_eq_right_iff.mpr (fun h => absurd h hne_l), bind_ok]
    exact hpost hBase hdfBase

private theorem wrap6_no_routes {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (sa da : Std.Array U8 16#usize) (now : U64) (out out' : Slice U8)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hsrc_eq : rq.source = .V6 sa) (hdst_eq : rq.destination = .V6 da)
    (hw : fictionet_proto_ip.ipv6.write out
        { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
          hop_limit := rq.hop_limit.getD c.hop_limit, source := core.num.U128.from_be_bytes sa,
          destination := core.num.U128.from_be_bytes da } = ok (true, out')) :
    ∃ (eff : U64) (last6_new : U128 × U128 × Option U128),
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem s now rq out =
        ok ({ s with host := { s.host with now := eff, last6 := last6_new } }, out') ∧
      eff.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
      (∀ src' dst' nh', last6_new = (src', dst', some nh') →
        e6.any (fun e => decide (e.address = src')) = true ∧
        hop6Of c.gateway6 e6 dst' = some nh') := by
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := hinv.addr6
  have hcfg := hinv.cfgEq
  have hr6_0 : ¬ (s.host.routes6_len > 0#usize) := by rw [hinv.defaults.2.2]; scalar_tac
  let src128 := core.num.U128.from_be_bytes sa
  let dst128 := core.num.U128.from_be_bytes da
  let eff : U64 := if ipCallNow now > s.host.now then ipCallNow now else s.host.now
  have heff_ok : (if ipCallNow now > s.host.now then ok (ipCallNow now) else ok s.host.now) = ok eff := by
    dsimp only [eff]; split_ifs <;> rfl
  have heff_ge : eff.val = max (min now.val (U64.max - 1)) s.host.now.val := callEff_val now s.host.now
  let hBase : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { s.host with config := s.host.config, now := eff }
  obtain ⟨last6_new, hlast6_step, hlast6_inv⟩ :
      ∃ l6 : U128 × U128 × Option U128,
        (if (hBase.last6.1 != src128) || (hBase.last6.2.1 != dst128) then do
          let o1 ← Host.next_hop6_v6 mem hBase src128 dst128
          ok (src128, dst128, o1, hBase.last6_until)
         else ok (hBase.last6.1, hBase.last6.2.1, hBase.last6.2.2, hBase.last6_until)) =
          ok (l6.1, l6.2.1, l6.2.2, hBase.last6_until) ∧
        ∀ src' dst' nh', l6 = (src', dst', some nh') →
          e6.any (fun e => decide (e.address = src')) = true ∧
          hop6Of c.gateway6 e6 dst' = some nh' := by
    by_cases hne_l : ((hBase.last6.1 != src128) || (hBase.last6.2.1 != dst128)) = true
    · obtain ⟨o1, ho1, ho1v⟩ :=
        ok_of_spec (next_hop6_v6_spec mem hBase s6 hs6 hs6le hinv.defaults.2.2 src128 dst128)
      rw [show hBase.config = c from hcfg, show s6.val.take hBase.v6_len.val = e6 from hs6eq] at ho1v
      refine ⟨(src128, dst128, o1), by simp [hne_l, ho1], ?_⟩
      intro src' dst' nh' heq'
      injection heq' with hs' hrest'
      injection hrest' with hd' hnh'
      subst hs'; subst hd'
      rw [ho1v] at hnh'
      by_cases hheld' : e6.any (fun e => decide (e.address = src128)) = true
      · rw [hheld'] at hnh'; exact ⟨hheld', by simpa using hnh'⟩
      · have hhf : e6.any (fun e => decide (e.address = src128)) = false := Bool.eq_false_iff.mpr hheld'
        rw [hhf] at hnh'; simp at hnh'
    · exact ⟨hBase.last6, by simp [hne_l], hinv.last6⟩
  refine ⟨eff, last6_new, ?_, heff_ge, hlast6_inv⟩
  have hne6 : (s.host.routes6_len != 0#usize) = false := by rw [hinv.defaults.2.2]; rfl
  have hwrap6 : wrap6 mem hBase rq.tos rq.protocol (rq.hop_limit.getD c.hop_limit) sa da out =
      ok ({ hBase with last6 := last6_new }, out') := by
    have hw6_step : wrap6 mem hBase rq.tos rq.protocol (rq.hop_limit.getD c.hop_limit) sa da out =
        ((if ((hBase.last6.1 != src128) || (hBase.last6.2.1 != dst128)) = true then do
            let o1 ← Host.next_hop6_v6 mem hBase src128 dst128
            ok (src128, dst128, o1, hBase.last6_until)
          else ok (hBase.last6.1, hBase.last6.2.1, hBase.last6.2.2, hBase.last6_until)) >>=
          fun (i2, i3, o, i4) =>
            fictionet_proto_ip.ipv6.write out
              { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
                hop_limit := rq.hop_limit.getD c.hop_limit, source := src128, destination := dst128 } >>=
            fun (_, out1) => ok ({ hBase with last6 := (i2, i3, o), last6_until := i4 }, out1)) := by
      unfold wrap6
      have hr6_0' : ¬ (hBase.routes6_len > 0#usize) := hr6_0
      have hne6' : (hBase.routes6_len != 0#usize) = false := hne6
      simp only [lift, bind_ok, hr6_0', hne6', Bool.false_eq_true, ↓reduceIte]
      rcases hBase.last6 with ⟨a, b, c0⟩
      change ((if (a != src128) = true then
          Host.next_hop6_v6 mem hBase src128 dst128 >>= fun o2 => ok (src128, dst128, o2, hBase.last6_until)
        else if (b != dst128) = true then
          Host.next_hop6_v6 mem hBase src128 dst128 >>= fun o2 => ok (src128, dst128, o2, hBase.last6_until)
        else ok (a, b, c0, hBase.last6_until)) >>=
        fun (i2, i3, o1, i4) =>
          fictionet_proto_ip.ipv6.write out
            { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
              hop_limit := rq.hop_limit.getD c.hop_limit, source := src128, destination := dst128 } >>=
          fun (_, out1) => ok ({ hBase with last6 := (i2, i3, o1), last6_until := i4 }, out1)) = _
      by_cases h1 : (a != src128) = true
      · simp only [h1, Bool.true_or, ↓reduceIte]; rfl
      · have h1f : (a != src128) = false := Bool.eq_false_iff.mpr h1
        by_cases h2 : (b != dst128) = true
        · simp only [h1f, h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; rfl
        · have h2f : (b != dst128) = false := Bool.eq_false_iff.mpr h2
          simp only [h1f, h2f, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hw6_step, hlast6_step, bind_tc_ok]
    rcases hln : last6_new with ⟨a, b, c0⟩
    change (fictionet_proto_ip.ipv6.write out
            { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
              hop_limit := rq.hop_limit.getD c.hop_limit, source := src128, destination := dst128 } >>=
        fun (_, out1) => ok ({ hBase with last6 := (a, b, c0), last6_until := hBase.last6_until }, out1)) = _
    rw [hw, bind_tc_ok]
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap Ip.wrap_packet
  rw [ip_call_time_eq, bind_ok, heff_ok, bind_ok]
  cases hhl : rq.hop_limit with
  | none =>
    simp only [bind_ok, hsrc_eq, hdst_eq]
    have hhl_eq : s.host.config.hop_limit = c.hop_limit := by rw [hcfg]
    have hwrap6' : wrap6 mem hBase rq.tos rq.protocol c.hop_limit sa da out =
        ok ({ hBase with last6 := last6_new }, out') := by simpa [hhl] using hwrap6
    change ((if (s.host.routes6_len != 0#usize) = true then Host.set_now mem hBase (ipCallNow now) else ok hBase) >>=
      fun host1 => wrap6 mem host1 rq.tos rq.protocol s.host.config.hop_limit sa da out >>=
        fun (host2, out1) => ok ({ s with host := host2 }, out1)) = _
    rw [hne6]; simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
    rw [hhl_eq, hwrap6', bind_tc_ok]
  | some h =>
    simp only [bind_ok, hsrc_eq, hdst_eq]
    have hwrap6' : wrap6 mem hBase rq.tos rq.protocol h sa da out =
        ok ({ hBase with last6 := last6_new }, out') := by simpa [hhl] using hwrap6
    change ((if (s.host.routes6_len != 0#usize) = true then Host.set_now mem hBase (ipCallNow now) else ok hBase) >>=
      fun host1 => wrap6 mem host1 rq.tos rq.protocol h sa da out >>=
        fun (host2, out1) => ok ({ s with host := host2 }, out1)) = _
    rw [hne6]; simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
    rw [hwrap6', bind_tc_ok]

/-! ## Master UNCONDITIONAL specification for `Ip.header`, `Ip.want`, and `Ip.wrap` -/

/-- Shared specification predicate for `Ip.header`, `Ip.want`, and `Ip.wrap`. -/
def HeaderSpecProp {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) : Prop :=
  ∃ o,
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header mem s rq = ok o ∧
    (∀ hd, o = .Now hd →
      hd.len.val ≤ c.mtu.val ∧ hd.least.val = 0 ∧
      hd.requested.bytes.val = hd.len.val + rq.payload.val ∧
      (∀ (now : U64) (t : Nat) (out : Slice U8),
        out.length = hd.len.val + rq.payload.val →
        ∃ s' out' e q',
          Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem s now rq out =
            ok (s', out') ∧
          out'.length = out.length ∧
          out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q' ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e =
            [.send (sendOf rq (wire (out.val.drop hd.len.val)))] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e =
            [.frame ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some t ∧
          s'.host.now.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
          s'.host.icmp.count = s.host.icmp.count ∧
          s'.reasm = s.reasm ∧ q'.reasm = q.reasm ∧
          IpInv mem c e4 e6 g4 g6 s' q') ∧
      (∀ (t : Nat) (why : fictionet_interface_datagrams.SendRefusal),
        ∃ e, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [.unsent (sendRefusalOf why)] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e =
          [.send (sendOf rq (List.replicate rq.payload.val 0))] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [.refused (sendRefusalOf why)] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e =
          [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = none)) ∧
    (o = .Later → ∀ (now : U64) s',
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want mem s now rq = ok s' →
      (s'.host.want_wake = 0#u64 ∨
        (s'.host.want_wake ≠ core.num.U64.MAX ∧ max (min now.val (U64.max - 1)) s.host.now.val < s'.host.want_wake.val)) ∧
      ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s' = ok w ∧
        w.val ≠ U64.max) ∧
    (∀ f, o = .Never f → ∀ t : Nat,
      ∃ e, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e =
          [.send (sendOf rq (List.replicate rq.payload.val 0))] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [.refused (sendRefusalOf f)] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = none)

/-- Read back the translated IPv4 header decision at the current path limit. -/
theorem header_for_v4_run {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (c : Config)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (sa da : Std.Array U8 4#usize)
    (hcfg : s.host.config = c) (hsrc_eq : rq.source = .V4 sa)
    (hdst_eq : rq.destination = .V4 da) (most4 : U32)
    (cap : Host.payload_max4 mem s.host (core.num.U32.from_be_bytes da) = ok most4)
    (b : Bool) (hb : Host.holds4 mem s.host (core.num.U32.from_be_bytes sa) = ok b)
    (hcached : s.host.last4.1 = core.num.U32.from_be_bytes da → s.host.last4.2.isSome = true →
      s.host.last4_source = core.num.U32.from_be_bytes sa → b = true) :
    let src32 := core.num.U32.from_be_bytes sa
    let dst32 := core.num.U32.from_be_bytes da
    let ttl := rq.hop_limit.getD c.hop_limit
    let boot4 : Bool := rq.initializing && decide (rq.protocol = UDP) && decide (src32 = 0#u32) &&
      decide (dst32 = core.num.U32.MAX)
    Host.header_for mem s.host rq =
        ((if ttl = 0#u8 then ok (.Never .Arguments)
         else do
           let i ← src32 >>> 24#i32
           if i = 0#u32 then
             if boot4 = true then do
               let i1 ← dst32 >>> 24#i32
               if (decide (i1 = 0#u32) || decide (i1 = 127#u32)) = true then ok (.Never .Arguments)
               else do
                 let hop ← Host.next_hop4_for mem s.host src32 dst32 rq.tos
                 match hop with
                 | none => ok (.Never .NoRoute)
                 | some next_hop =>
                   if rq.payload > most4 then ok (.Never .TooLarge)
                   else do
                     let i2 ← fictionet_interface_datagrams.length v4.HEADER
                     let i3 ← i2 + rq.payload
                     ok (.Now ⟨v4.HEADER, ⟨next_hop, i3, rq.tos⟩, 0#usize⟩)
             else ok (.Never .Arguments)
           else do
             let b ← Host.holds4 mem s.host src32
             if b = true then do
               let i1 ← dst32 >>> 24#i32
               if (decide (i1 = 0#u32) || decide (i1 = 127#u32)) = true then ok (.Never .Arguments)
               else do
                 let hop ←
                   match s.host.last4.2 with
                   | none => Host.next_hop4_for mem s.host src32 dst32 rq.tos
                   | some nh =>
                     if s.host.last4.1 = dst32 then do
                       let a ← fictionet_core.addresses.Address.v4 nh
                       ok (some a)
                     else Host.next_hop4_for mem s.host src32 dst32 rq.tos
                 match hop with
                 | none => ok (.Never .NoRoute)
                 | some next_hop =>
                   if rq.payload > most4 then ok (.Never .TooLarge)
                   else do
                     let i2 ← fictionet_interface_datagrams.length v4.HEADER
                     let i3 ← i2 + rq.payload
                     ok (.Now ⟨v4.HEADER, ⟨next_hop, i3, rq.tos⟩, 0#usize⟩)
             else ok (.Never .Arguments)) :
          Result (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
            fictionet_interface_datagrams.SendRefusal)) := by
  intro src32 dst32 ttl boot4
  obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show core.num.U32.from_be_bytes sa >>> 24#i32 ⦃ r => r.val = src32.val / 2 ^ 24 ⦄ by
    step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
  obtain ⟨d24, hd24, hd24v⟩ := ok_of_spec (show core.num.U32.from_be_bytes da >>> 24#i32 ⦃ r => r.val = dst32.val / 2 ^ 24 ⦄ by
    step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
  have hnh : Host.next_hop4_for mem s.host src32 dst32 rq.tos =
      (Host.next_hop4_for_at mem s.host src32 dst32 rq.tos s.host.now >>= fun hop =>
        match hop with
        | none => ok none
        | some nh => do
          let a ← fictionet_core.addresses.Address.v4 nh
          ok (some a)) := rfl
  rw [hnh]
  unfold Host.header_for
  rw [hdst_eq, hsrc_eq]
  cases hhl : rq.hop_limit with
  | none =>
    simp only [bind_ok]
    show (if s.host.config.hop_limit = 0#u8 then _ else _) = _
    simp only [lift, bind_ok, hd24, hs24, hb, cap, ttl, hhl, Option.getD, hcfg, src32, dst32, boot4,
      initialization4]
    by_cases ht : c.hop_limit = 0#u8
    · simp only [ht, ↓reduceIte]
    simp only [ht, ↓reduceIte]
    have hcached'' := hcached
    split
    · rename_i hbad
      by_cases hs0 : s24 = 0#u32
      · by_cases hboot : (rq.initializing && decide (rq.protocol = UDP) &&
            decide (core.num.U32.from_be_bytes sa = 0#u32) &&
            decide (core.num.U32.from_be_bytes da = core.num.U32.MAX)) = true
        · simp [hs0, hboot, hbad]
        · simp [hs0, hboot]
      · cases b <;> simp [hs0, hbad]
    · rename_i hbad
      rcases hl : s.host.last4 with ⟨i1, cached⟩
      rw [hl] at hcached''
      show (Bind.bind (m := Result) (_ : Result (Option U32)) _) = _
      have hto (m : U32) (hop : Option fictionet_core.addresses.Address) :
          header_to { rq with source := .V4 sa, destination := .V4 da, hop_limit := none, options := () }
            v4.HEADER m hop =
          (match hop with
            | none => ok (.Never .NoRoute)
            | some next_hop =>
              if rq.payload > m then ok (.Never .TooLarge)
              else do
                let i2 ← fictionet_interface_datagrams.length v4.HEADER
                let i3 ← i2 + rq.payload
                ok (.Now ⟨v4.HEADER, ⟨next_hop, i3, rq.tos⟩, 0#usize⟩)) := by
        cases hop <;> rfl
      by_cases hi : i1 = core.num.U32.from_be_bytes da
      all_goals
        simp only [hi, ↓reduceIte, bind_tc_ok, bind_ok]
        by_cases hs0 : s24 = 0#u32
        all_goals simp only [hs0, ↓reduceIte, Bool.false_eq_true]
      all_goals (simp only [hto])
      all_goals (try generalize (0#usize : Usize) = z0)
      all_goals
        split_ifs <;> (try rfl) <;> (try (congr 1; funext hop; cases hop <;> rfl))
      all_goals (try simp only [bind_tc_eq, Std.bind_assoc])
      all_goals (try (congr 1; funext hop; cases hop <;> rfl))
      all_goals (try (cases cached <;> rfl))
      all_goals (try (cases cached <;> simp_all <;> rfl))
  | some h =>
    simp only [bind_ok]
    show (if h = 0#u8 then _ else _) = _
    simp only [lift, bind_ok, hd24, hs24, hb, cap, ttl, hhl, Option.getD, hcfg, src32, dst32, boot4,
      initialization4]
    by_cases ht : h = 0#u8
    · simp only [ht, ↓reduceIte]
    simp only [ht, ↓reduceIte]
    have hcached'' := hcached
    split
    · rename_i hbad
      by_cases hs0 : s24 = 0#u32
      · by_cases hboot : (rq.initializing && decide (rq.protocol = UDP) &&
            decide (core.num.U32.from_be_bytes sa = 0#u32) &&
            decide (core.num.U32.from_be_bytes da = core.num.U32.MAX)) = true
        · simp [hs0, hboot, hbad]
        · simp [hs0, hboot]
      · cases b <;> simp [hs0, hbad]
    · rename_i hbad
      rcases hl : s.host.last4 with ⟨i1, cached⟩
      rw [hl] at hcached''
      show (Bind.bind (m := Result) (_ : Result (Option U32)) _) = _
      have hto (m : U32) (hop : Option fictionet_core.addresses.Address) :
          header_to { rq with source := .V4 sa, destination := .V4 da, hop_limit := some h, options := () }
            v4.HEADER m hop =
          (match hop with
            | none => ok (.Never .NoRoute)
            | some next_hop =>
              if rq.payload > m then ok (.Never .TooLarge)
              else do
                let i2 ← fictionet_interface_datagrams.length v4.HEADER
                let i3 ← i2 + rq.payload
                ok (.Now ⟨v4.HEADER, ⟨next_hop, i3, rq.tos⟩, 0#usize⟩)) := by
        cases hop <;> rfl
      by_cases hi : i1 = core.num.U32.from_be_bytes da
      all_goals
        simp only [hi, ↓reduceIte, bind_tc_ok, bind_ok]
        by_cases hs0 : s24 = 0#u32
        all_goals simp only [hs0, ↓reduceIte, Bool.false_eq_true]
      all_goals (simp only [hto])
      all_goals (try generalize (0#usize : Usize) = z0)
      all_goals
        split_ifs <;> (try rfl) <;> (try (congr 1; funext hop; cases hop <;> rfl))
      all_goals (try simp only [bind_tc_eq, Std.bind_assoc])
      all_goals (try (congr 1; funext hop; cases hop <;> rfl))
      all_goals (try (cases cached <;> rfl))
      all_goals (try (cases cached <;> simp_all <;> rfl))

theorem bind_eq_ok_elim {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (m >>= f) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  cases m
  · rename_i a; exact ⟨a, rfl, by simpa only [bind_tc_ok] using h⟩
  · simp_all
  · simp_all

/-- Once the native IPv4 header accepts the source and route, a payload
over the learned path limit is refused before packet construction. -/
theorem header_ipv4_path_oversize {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (sa da : Std.Array U8 4#usize)
    (hsrc : rq.source = .V4 sa) (hdst : rq.destination = .V4 da)
    (probe : U32) (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (route : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      mem s { rq with payload := probe } = ok (.Now hd))
    (most4 : U32) (cap : Host.payload_max4 mem s.host (core.num.U32.from_be_bytes da) = ok most4)
    (oversize : rq.payload > most4) :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      mem s rq = ok (.Never .TooLarge) := by
  -- NOT PROVED (yet): needs the normal form of the native `Host::header_for` without the
  -- ownership premise of `header_for_v4_run` (this statement has no invariant to supply it).
  -- RULING calls.md #3 (2026-12-03): keep native PMTU expiry (Linux = RFC 1191 6.3 / RFC 8201 5.3). Expiry is the spec's increase step; IpInv must let path-MTU records expire across clock moves; config premise path_mtu_expiry_ms >= 300000; spec stamps tooBigAt only on a decrease (witness run first).
  sorry

/-- A payload over the link limit is over any learned IPv4 path limit. -/
theorem header_ipv4_oversize {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (sa da : Std.Array U8 4#usize)
    (hsrc : rq.source = .V4 sa) (hdst : rq.destination = .V4 da)
    (probe : U32) (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (route : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      mem s { rq with payload := probe } = ok (.Now hd))
    (oversize : rq.payload > s.host.payload_max.1) :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      mem s rq = ok (.Never .TooLarge) := by
  -- NOT PROVED (yet): rests on `header_ipv4_path_oversize`, and `Host::payload_max4` now reads
  -- the IPv4 path MTU arena, whose success this statement does not assume.
  -- RULING calls.md #3 (2026-12-03): keep native PMTU expiry (Linux = RFC 1191 6.3 / RFC 8201 5.3). Expiry is the spec's increase step; IpInv must let path-MTU records expire across clock moves; config premise path_mtu_expiry_ms >= 300000; spec stamps tooBigAt only on a decrease (witness run first).
  sorry

private theorem header_spec_v4 {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (da : Std.Array U8 4#usize)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (hdst_eq : rq.destination = .V4 da) :
    HeaderSpecProp mem c e4 e6 g4 g6 s q rq := by
  unfold HeaderSpecProp Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨hmtu_lo, hmtu_hi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  have hcfg := hinv.cfgEq
  have hpmax := hinv.pmax
  have huniq_cur : Ipv4IdentificationUnique (hostOf c e4 e6 g4 g6).mdl q.sent4 :=
    id_unique_of_atomic _ (hostOf_mdl_pos c e4 e6 g4 g6) q.sent4 hinv.sent4Atomic
  have mkNever4Arg : ∀ (hbad : ¬ ∃ dg, Ipv4Built (hostOf c e4 e6 g4 g6) 0
      (sendOf rq (List.replicate rq.payload.val 0)) dg) (t : Nat),
      ∃ e, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e =
          [.send (sendOf rq (List.replicate rq.payload.val 0))] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [.refused .arguments] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = none := by
    intro hbad t
    refine ⟨.send4 t 0 (sendOf rq (List.replicate rq.payload.val 0)) .refused [] (.refused .arguments),
      ⟨(by intro h; cases h), q.paths, ⟨rfl, fun ⟨_, dg, _, hs, _⟩ => hbad ⟨dg, hs.1⟩⟩, rfl,
        Or.inl ⟨rfl, hbad⟩, by simpa using huniq_cur, by cases q; simp⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  cases hsrc_eq : rq.source with
  | V6 sa =>
    have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
      unfold Host.header_for; simp [hdst_eq, hsrc_eq]
    refine ⟨.Never .Arguments, hhf, (fun _ h => by cases h), (fun h => by cases h), ?_⟩
    intro f hf; injection hf with hf; subst hf
    exact mkNever4Arg (fun ⟨_, hb⟩ => by
      have hlen := hb.2.1
      change (addrOf rq.source).length = 4 at hlen
      rw [hsrc_eq] at hlen
      change (wire sa.val).length = 4 at hlen
      rw [wire_length] at hlen
      have hsl : sa.val.length = 16 := by simp
      omega)
  | V4 sa =>
    set src32 := core.num.U32.from_be_bytes sa
    set dst32 := core.num.U32.from_be_bytes da
    let ttl : U8 := rq.hop_limit.getD c.hop_limit
    have httl_cases : (rq.hop_limit = none ∧ ttl = c.hop_limit) ∨ rq.hop_limit = some ttl := by
      cases hhl : rq.hop_limit with
      | none => left; exact ⟨rfl, by simp [ttl, hhl]⟩
      | some h => right; simp [ttl, hhl]
    obtain ⟨t4, ht4, hn4, hlen4, hcache4, hfloor4⟩ := hinv.pmtu4
    obtain ⟨most4, cap, most4Value⟩ := IpLayerPmtu.payload_max4_native mem s.host ht4
      (fun _ => ⟨by omega, by omega⟩) dst32
    have hmost4_link : most4.val ≤ c.mtu.val - 20 := by
      rw [most4Value, ← hpmax.1]
      exact IpLayerPmtu.payload4_le s.host t4 dst32
    have cacheLimit : q.pmtu4.limit c.mtu.val dst32.bv = most4.val + 20 := by
      rw [hcache4, IpLayerPmtu.ipv4CacheOf_limit _ _ hn4, most4Value]
      unfold IpLayerPmtu.payload4
      rw [hpmax.1]
      split
      · rename_i live
        have hslot : dst32.val % s.host.path_mtu_entries.1.val < t4.val.length := by
          rw [hn4]; have := Nat.mod_lt dst32.val (show 0 < 61 by decide)
          simp only [Slice.length] at hlen4; omega
        have member : IpLayerPmtu.pathSlot4 t4 s.host.path_mtu_entries.1.val dst32 ∈ t4.val := by
          rw [IpLayerPmtu.pathSlot4_eq _ _ _ hslot]
          exact List.getElem_mem _
        have hnz : (IpLayerPmtu.pathSlot4 t4 s.host.path_mtu_entries.1.val dst32).mtu ≠ 0#u16 := by
          intro hz
          simp [IpLayerPmtu.holds4, hz] at live
        have floor := hfloor4 _ member hnz
        omega
      · omega
    have currentLimit (pay : List UInt8) :
        Whole.sendLimit4 (hostOf c e4 e6 g4 g6) q.paths q.pmtu4 (sendOf rq pay) = most4.val + 20 := by
      unfold Whole.sendLimit4
      simp only [hostOf, RfcFormIpReading.ipHostOf, Bool.false_eq_true, ↓reduceIte,
        HostPaths.sendLimit, discovers, sendKey, sendOf, RfcFormIpReading.ipSendOf,
        hdst_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire]
      rw [← u32_from_be_bytes_wire da, addr4_natBytes]
      exact cacheLimit
    let boot4 : Bool := rq.initializing && decide (rq.protocol = UDP) && decide (src32 = 0#u32) &&
      decide (dst32 = core.num.U32.MAX)
    have hholds4' : Host.holds4 mem s.host src32 = ok (e4.any (fun e => e.address == src32)) := by
      obtain ⟨r, hr, hrv⟩ := ok_of_spec (holds4_spec mem s.host s4 hs4 hs4le src32)
      rw [hs4eq] at hrv; rw [hr, hrv]
      congr 1; apply List.any_congr rfl; intro e; by_cases h : e.address = src32 <;> simp [h]
    have hhf_v4 := header_for_v4_run mem s c rq sa da hcfg hsrc_eq hdst_eq most4 cap
      (e4.any (fun e => e.address == src32)) hholds4' (fun hd hsome hsrc => by
        rcases hl : s.host.last4 with ⟨d0, h0⟩
        cases h0 with
        | none => rw [hl] at hsome; cases hsome
        | some nh =>
          have := hinv.last4Source d0 nh hl
          rw [hsrc] at this
          simpa [beq_iff_eq] using this)
    dsimp only at hhf_v4
    simp only [show rq.hop_limit.getD c.hop_limit = ttl from rfl,
      show core.num.U32.from_be_bytes sa = src32 from rfl,
      show core.num.U32.from_be_bytes da = dst32 from rfl,
      show (rq.initializing && decide (rq.protocol = UDP) && decide (src32 = 0#u32) &&
        decide (dst32 = core.num.U32.MAX)) = boot4 from rfl] at hhf_v4
    by_cases httl0 : ttl = 0#u8
    · have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
        rw [hhf_v4]; simp only [httl0, ↓reduceIte]
      refine ⟨.Never .Arguments, hhf, (fun _ h => by cases h), (fun h => by cases h), ?_⟩
      intro f hf; injection hf with hf; subst hf
      exact mkNever4Arg (fun ⟨dg, hb⟩ => by
        have httl_v : dg.header.ttl.toNat = 0 := by
          have h1 : dg.header.ttl.toNat =
              (rq.hop_limit.map (·.val)).getD (hostOf c e4 e6 g4 g6).defaultTtl := by
            simpa [sendOf, RfcFormIpReading.ipSendOf] using hb.2.2.2.2.2.2.2.1
          have h2 : (rq.hop_limit.map (·.val)).getD (hostOf c e4 e6 g4 g6).defaultTtl = ttl.val := by
            rcases httl_cases with ⟨hnone, hteq⟩ | hsome
            · rw [hnone, hteq]; rfl
            · rw [hsome]; rfl
          rw [h1, h2, httl0]; rfl
        exact hb.may_send.1 httl_v)
    · have httl_nz : ttl.val ≠ 0 := fun e => httl0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show src32 >>> 24#i32 ⦃ r => r.val = src32.val / 2 ^ 24 ⦄ by
        step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
      obtain ⟨d24, hd24, hd24v⟩ := ok_of_spec (show dst32 >>> 24#i32 ⦃ r => r.val = dst32.val / 2 ^ 24 ⦄ by
        step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
      have hholds4 : Host.holds4 mem s.host src32 = ok (e4.any (fun e => e.address == src32)) := by
        obtain ⟨r, hr, hrv⟩ := ok_of_spec (holds4_spec mem s.host s4 hs4 hs4le src32)
        rw [hs4eq] at hrv; rw [hr, hrv]
        congr 1; apply List.any_congr rfl; intro e; by_cases h : e.address = src32 <;> simp [h]
      -- Helper for the common post-source-check IPv4 body (given `hop_eval` matching `hop4For`)
      have hbody4 :
          ∀ (hopAct : Result (Option fictionet_core.addresses.Address)),
          ((src32.val / 2 ^ 24 = 0 ∧ rq.initializing = true ∧ rq.protocol.val = 17 ∧
              src32.val = 0 ∧ dst32.val = 4294967295) ∨
           (src32.val / 2 ^ 24 ≠ 0 ∧ e4.any (fun e => e.address == src32) = true)) →
          hopAct = ok ((hop4For c e4 (redirOf s.host) src32 dst32 rq.tos).map
            (fun y => .V4 (core.num.U32.to_be_bytes y))) →
          ∃ o : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
              fictionet_interface_datagrams.SendRefusal,
            (do
              let i1 ← dst32 >>> 24#i32
              if (decide (i1 = 0#u32) || decide (i1 = 127#u32)) = true then ok (.Never .Arguments)
              else do
                let hop ← hopAct
                match hop with
                | none => ok (.Never .NoRoute)
                | some next_hop =>
                  if rq.payload > most4 then ok (.Never .TooLarge)
                  else do
                    let i2 ← fictionet_interface_datagrams.length v4.HEADER
                    let i3 ← i2 + rq.payload
                    ok (.Now ⟨v4.HEADER, ⟨next_hop, i3, rq.tos⟩, 0#usize⟩)) = ok o ∧
            (∀ hd, o = .Now hd →
              hd.len.val ≤ c.mtu.val ∧ hd.least.val = 0 ∧
              hd.requested.bytes.val = hd.len.val + rq.payload.val ∧
              (∀ (now : U64) (t : Nat) (out : Slice U8),
                out.length = hd.len.val + rq.payload.val →
                ∃ s' out' e q',
                  Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem s now rq out = ok (s', out') ∧
                  out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
                  Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q' ∧
                  (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
                  (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [.send (sendOf rq (wire (out.val.drop hd.len.val)))] ∧
                  (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [] ∧
                  (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [.frame ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩] ∧
                  (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some t ∧
                  s'.host.now.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
                  s'.host.icmp.count = s.host.icmp.count ∧
                  s'.reasm = s.reasm ∧ q'.reasm = q.reasm ∧
                  IpInv mem c e4 e6 g4 g6 s' q') ∧
              (∀ (t : Nat) (why : fictionet_interface_datagrams.SendRefusal),
                ∃ e, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [.unsent (sendRefusalOf why)] ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [.send (sendOf rq (List.replicate rq.payload.val 0))] ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [.refused (sendRefusalOf why)] ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e =
                  [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val] ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = none)) ∧
            (o = .Later → ∀ (now : U64) s',
              Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want mem s now rq = ok s' →
              (s'.host.want_wake = 0#u64 ∨
                (s'.host.want_wake ≠ core.num.U64.MAX ∧ max (min now.val (U64.max - 1)) s.host.now.val < s'.host.want_wake.val)) ∧
              ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s' = ok w ∧
                w.val ≠ U64.max) ∧
            (∀ f, o = .Never f → ∀ t : Nat,
              ∃ e, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [.send (sendOf rq (List.replicate rq.payload.val 0))] ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [.refused (sendRefusalOf f)] ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = none) := by
        intro hopAct hsrc_ok hhopAct
        by_cases hdst0 : dst32.val / 2 ^ 24 = 0
        · have heq0 : d24 = 0#u32 := UScalar.eq_of_val_eq (by rw [hd24v, hdst0]; rfl)
          refine ⟨.Never .Arguments, by rw [hd24]; simp only [bind_ok, heq0, decide_true, Bool.true_or, ↓reduceIte],
            (fun _ h => by cases h), (fun h => by cases h), ?_⟩
          intro f hf; injection hf with hf; subst hf
          exact mkNever4Arg (fun ⟨dg, hb⟩ => by
            have hdg_dst : dg.header.dst.toNat = dst32.val := by
              have h1 : dg.header.dst = addr4 (wire da.val) := by
                simpa [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire] using hb.2.2.2.2.1
              rw [← u32_from_be_bytes_wire da, addr4_natBytes] at h1
              exact congrArg BitVec.toNat h1
            have hntn := hb.destination_not_this_network
            unfold v4IsThisNetwork at hntn
            rw [hdg_dst] at hntn; exact hntn (by omega))
        · have hne0 : d24 ≠ 0#u32 := by intro h; exact hdst0 (by rw [← hd24v, h]; rfl)
          -- RFC 1122 3.2.1.3(g): unconditional `127/8` destination refusal
          by_cases hdst_lb : dst32.val / 2 ^ 24 = 127
          · have heq127 : d24 = 127#u32 := UScalar.eq_of_val_eq (by rw [hd24v, hdst_lb]; rfl)
            have h1270 : ¬ (127#u32 = 0#u32) := by decide
            refine ⟨.Never .Arguments, by
                rw [hd24]; simp only [bind_ok, heq127, h1270, decide_false, decide_true,
                  Bool.false_or, ↓reduceIte],
              (fun _ h => by cases h), (fun h => by cases h), ?_⟩
            intro f hf; injection hf with hf; subst hf
            exact mkNever4Arg (fun ⟨dg, hb⟩ => by
              have hdg_dst : dg.header.dst.toNat = dst32.val := by
                have h1 : dg.header.dst = addr4 (wire da.val) := by
                  simpa [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire] using hb.2.2.2.2.1
                rw [← u32_from_be_bytes_wire da, addr4_natBytes] at h1
                exact congrArg BitVec.toNat h1
              have hnlb := hb.destination_not_loopback
              unfold v4IsLoopback at hnlb
              rw [hdg_dst] at hnlb; exact hnlb (by omega))
          have hdst_nlb : dst32.val / 2 ^ 24 ≠ 127 := hdst_lb
          have hne127 : d24 ≠ 127#u32 := by intro h; exact hdst_nlb (by rw [← hd24v, h]; rfl)
          have hfh4 := firstHop4_of_hop4For c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths
            src32 dst32 rq.tos
          cases hhop_case : hop4For c e4 (redirOf s.host) src32 dst32 rq.tos with
          | none =>
            rw [hhop_case] at hhopAct hfh4
            simp only [Option.map_none] at hhopAct
            refine ⟨.Never .NoRoute, by
              rw [hd24]; simp only [bind_ok, hne0, hne127, decide_false, Bool.or_self,
                Bool.false_eq_true, ↓reduceIte]; rw [hhopAct]; simp only [bind_ok],
              (fun _ h => by cases h), (fun h => by cases h), ?_⟩
            intro f hf t; injection hf with hf; subst hf
            have hno : ¬ ∃ nh, FirstHop (hostOf c e4 e6 g4 g6) q.paths
                (sendKey (sendOf rq (List.replicate rq.payload.val 0))) nh := by
              simpa [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                RfcFormIpReading.ipAddrOf, ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire] using hfh4
            refine ⟨.send4 t t (sendOf rq (List.replicate rq.payload.val 0)) .refused [] (.refused .noRoute),
              ⟨(by intro h; cases h), q.paths, ⟨rfl, fun ⟨nh, _, _, hs, _⟩ =>
                hno ⟨nh, hs.2.1⟩⟩, rfl,
                Or.inr (Or.inl ⟨rfl, hno⟩), by simpa using huniq_cur, by cases q; simp⟩,
              rfl, rfl, rfl, rfl, rfl⟩
          | some nh =>
            rw [hhop_case] at hhopAct hfh4
            simp only [Option.map_some] at hhopAct
            obtain ⟨hfh_nh, paths', hcache', hpaths'⟩ := hfh4
            by_cases hbig : rq.payload > most4
            · have hgt : most4.val < rq.payload.val := by scalar_tac
              refine ⟨.Never .TooLarge, by
                rw [hd24]; simp only [bind_ok, hne0, hne127, decide_false, Bool.or_self,
                  Bool.false_eq_true, ↓reduceIte]; rw [hhopAct]; simp only [bind_ok, hbig, ↓reduceIte],
                (fun _ h => by cases h), (fun h => by cases h), ?_⟩
              intro f hf t; injection hf with hf; subst hf
              have hfh_key : FirstHop (hostOf c e4 e6 g4 g6) q.paths
                  (sendKey (sendOf rq (List.replicate rq.payload.val 0))) (natBytes 4 nh.val) := by
                simpa [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                  RfcFormIpReading.ipAddrOf, ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire] using hfh_nh
              have hno_fit : ¬ ∃ nh' dg' st'',
                  Ipv4Sendable (hostOf c e4 e6 g4 g6) q.paths 0 (sendOf rq (List.replicate rq.payload.val 0))
                    nh' dg' st'' ∧
                  dg'.header.totalLength.toNat ≤ Whole.sendLimit4 (hostOf c e4 e6 g4 g6) q.paths q.pmtu4
                    (sendOf rq (List.replicate rq.payload.val 0)) := by
                rintro ⟨_, dg', _, ⟨hbd', _⟩, hfit⟩
                rw [currentLimit] at hfit
                obtain ⟨b, henc'⟩ := hbd'.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                have hpay' := hbd'.2.2.2.2.2.2.2.2.2.2.2.1
                have hlen_ge : 20 + dg'.payload.length ≤ dg'.header.totalLength.toNat := by
                  have hmd := henc'.2.2.2.2
                  unfold ipv4Meaning at hmd
                  dsimp only at hmd
                  split at hmd
                  · rename_i hcond
                    split at hmd
                    · cases hmd
                      have hbl : v4TotalLength b < 65536 := by
                        unfold v4TotalLength be16
                        have := IpLayerWire.beNat_lt b 2 2; omega
                      have hpl : (slice b (v4HeaderLen b) (v4TotalLength b - v4HeaderLen b)).length ≤
                          v4TotalLength b - v4HeaderLen b := by simp [slice]
                      have hhl : 20 ≤ v4HeaderLen b := by unfold v4HeaderLen; omega
                      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbl]
                      omega
                    · cases hmd
                  · cases hmd
                have hpay_len : dg'.payload.length = rq.payload.val := by
                  dsimp only [sendOf, RfcFormIpReading.ipSendOf] at hpay'; rw [hpay', List.length_replicate]
                omega
              have hbuilt_disj :
                  (∃ dg, Ipv4Built (hostOf c e4 e6 g4 g6) 0 (sendOf rq (List.replicate rq.payload.val 0)) dg) ∨
                  (20 + (sendOf rq (List.replicate rq.payload.val 0)).payload.length > 65535 ∧
                    ∃ dg, Ipv4Built (hostOf c e4 e6 g4 g6) 0
                      { sendOf rq (List.replicate rq.payload.val 0) with payload := [] } dg) := by
                by_cases h65 : rq.payload.val ≤ 65515
                · left
                  have hbuf_max : 20 + (List.replicate rq.payload.val (0 : UInt8)).length ≤ Usize.max := by
                    rw [List.length_replicate]
                    have h65u : (65535#usize : Usize).val ≤ Usize.max := by scalar_tac
                    change 65535 ≤ Usize.max at h65u
                    omega
                  let buf := mkBuf 20 (List.replicate rq.payload.val 0) hbuf_max
                  obtain ⟨_, dg, _, _, _, _, _, _, _, hbuilt_buf⟩ :=
                    ipv4_built_of_write c e4 e6 g4 g6 hinv.cfgOk rq sa da buf 0 hsrc_eq hdst_eq
                      (by rw [mkBuf_length, List.length_replicate]; omega)
                      (by rw [mkBuf_length, List.length_replicate]; omega)
                      httl_nz hsrc_ok hdst0 hdst_nlb
                  have hdrop_buf : wire (buf.val.drop 20) = List.replicate rq.payload.val 0 := by
                    rw [wire_drop]; exact mkBuf_drop 20 _ _
                  rw [hdrop_buf] at hbuilt_buf
                  exact ⟨dg, hbuilt_buf⟩
                · right
                  have hgt65 : 20 + (sendOf rq (List.replicate rq.payload.val 0)).payload.length > 65535 := by
                    change 20 + (List.replicate rq.payload.val (0 : UInt8)).length > 65535
                    rw [List.length_replicate]; omega
                  refine ⟨hgt65, ?_⟩
                  have hbuf_max : 20 + ([] : List UInt8).length ≤ Usize.max := by
                    have h20u : (20#usize : Usize).val ≤ Usize.max := by scalar_tac
                    change 20 ≤ Usize.max at h20u
                    simpa using h20u
                  let buf := mkBuf 20 [] hbuf_max
                  obtain ⟨_, dg, _, _, _, _, _, _, _, hbuilt_buf⟩ :=
                    ipv4_built_of_write c e4 e6 g4 g6 hinv.cfgOk rq sa da buf 0 hsrc_eq hdst_eq
                      (by rw [mkBuf_length]; simp)
                      (by rw [mkBuf_length]; simp)
                      httl_nz hsrc_ok hdst0 hdst_nlb
                  have hdrop_buf : wire (buf.val.drop 20) = [] := by
                    rw [wire_drop]; exact mkBuf_drop 20 [] hbuf_max
                  rw [hdrop_buf] at hbuilt_buf
                  exact ⟨dg, hbuilt_buf⟩
              refine ⟨.send4 t 0 (sendOf rq (List.replicate rq.payload.val 0)) .refused [] (.refused .tooLarge),
                ⟨(by intro h; cases h), q.paths, ⟨rfl, hno_fit⟩, rfl,
                  Or.inr (Or.inr ⟨rfl, hbuilt_disj, ⟨natBytes 4 nh.val, hfh_key⟩⟩),
                  by simpa using huniq_cur, by cases q; simp⟩,
                rfl, rfl, rfl, rfl, rfl⟩
            · have hle_pay : rq.payload.val ≤ c.mtu.val - 20 := by
                have : rq.payload.val ≤ most4.val := by scalar_tac
                omega
              have hhdr4 : v4.HEADER = 20#usize := by
                unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
              obtain ⟨hlu, hluv⟩ := length_u32_ok 20#usize (by scalar_tac)
              let bytes4 : U32 := UScalar.ofNat (20 + rq.payload.val) (by change 20 + rq.payload.val ≤ 4294967295; omega)
              have hadd : (UScalar.cast .U32 20#usize : U32) + rq.payload = ok bytes4 := by
                have h : (UScalar.cast .U32 20#usize : U32) + rq.payload ⦃ x => x.val = 20 + rq.payload.val ⦄ := by
                  step as ⟨x, hx⟩; rw [hx, hluv]; rfl
                obtain ⟨x, hx, hxv⟩ := ok_of_spec h
                rw [hx]; congr 1; exact UScalar.eq_of_val_eq hxv
              let hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32) :=
                ⟨20#usize, ⟨.V4 (core.num.U32.to_be_bytes nh), bytes4, rq.tos⟩, 0#usize⟩
              have hres : (do
                  let i1 ← dst32 >>> 24#i32
                  if (decide (i1 = 0#u32) || decide (i1 = 127#u32)) = true then ok (.Never .Arguments)
                  else do
                    let hop ← hopAct
                    match hop with
                    | none => ok (.Never .NoRoute)
                    | some next_hop =>
                      if rq.payload > most4 then ok (.Never .TooLarge)
                      else do
                        let i2 ← fictionet_interface_datagrams.length v4.HEADER
                        let i3 ← i2 + rq.payload
                        ok (.Now ⟨v4.HEADER, ⟨next_hop, i3, rq.tos⟩, 0#usize⟩)) =
                  (ok (.Now hd) : Result (fictionet_core.layer.Sending
                    (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal)) := by
                rw [hd24]; simp only [hne0, hne127, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
                  bind_ok]
                rw [hhopAct]; simp only [bind_ok, hbig, ↓reduceIte, hhdr4, hlu, hadd, hd]
              refine ⟨.Now hd, hres, ?_, (fun h => by cases h), (fun _ h => by cases h)⟩
              intro hd' heq; injection heq with heq; subst heq
              refine ⟨by simp [hd]; omega, rfl, by simp [hd, bytes4], ?_, ?_⟩
              · intro now t out hout_len
                have hout_val : out.length = 20 + rq.payload.val := by simpa [hd] using hout_len
                have h20 : 20 ≤ out.length := by omega
                have hle_mtu : out.length ≤ c.mtu.val := by omega
                obtain ⟨out', dg, hw, hlen', hdrop', henc, htot, htos, hdg_at, hbuilt⟩ :=
                  ipv4_built_of_write c e4 e6 g4 g6 hinv.cfgOk rq sa da out 0
                    hsrc_eq hdst_eq h20 (by omega) httl_nz hsrc_ok hdst0 hdst_nlb
                obtain ⟨host_new, hwrap, hhost_r4, hhost_r6, hcfg', hpmax', hpmtu', hlinkMtu', hpmtu4', hacquiring', hv4', hv4l',
                  hv6', hv6l', hg4', hg4l', hg6', hg6l', hl6', hicmp', hlim', hlim4', hnow_ge,
                  hlast4', hlast4Redir', hlast4Src', hredir_case, hframe'⟩ :=
                  wrap4_no_routes mem c e4 e6 g4 g6 s q rq sa da now out out' hinv
                    hsrc_eq hdst_eq hsrc_ok hdst0 hw
                    -- NOT PROVED: a path held at the floor (`PathFloor::Held`, a Fragmentation Needed
                    -- below `ipv4_path_mtu_floor`) makes `Host::dont_fragment4` false, and the native then
                    -- sends a non-atomic datagram with a wrapping 16-bit Identification, which neither
                    -- `sent4Atomic` nor the spec's `Ipv4IdentificationUnique` over `cfg.mdl` admits.
                    -- RULING calls.md #5 (2026-12-03): Linux. Non-atomic sends not rate-limited; native change: keyed per-destination Identification counters (failing-first test, regen); profile clause replaces Ipv4IdentificationUnique for non-atomic sends; the notHeld premise on wrap_ipv4_atomic / ipv4_send_current_path_rfc comes out.
                    (fun _ _ => sorry)
                -- Choose `paths_fin` matching `redirOf host_new` (keeping or evicting redirect)!
                obtain ⟨paths_fin, hcache_fin, hpaths_fin, howedOk_fin⟩ :
                    ∃ paths_fin,
                      CacheAfterSend (hostOf c e4 e6 g4 g6) q.paths
                        ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩
                        (natBytes 4 nh.val) paths_fin ∧
                      PathsInv c (redirOf host_new) paths_fin ∧
                      ∀ f ∈ q.owed, OwedFrameOk c e4 e6 g4 g6 (redirOf host_new) f := by
                  rcases hredir_case with hsame | ⟨rs, rd, rt, rg, hred_was, hred_now, hqnil, hne_r⟩
                  · exact ⟨paths', hcache', by rw [hsame]; exact hpaths',
                      fun f hf => by rw [hsame]; exact hinv.owedOk f hf⟩
                  · have hp_was : PathsInv c (some (rs, rd, rt, rg)) q.paths := by
                      rw [← hred_was]; exact hinv.paths
                    have hhop_was : hop4For c e4 (some (rs, rd, rt, rg)) src32 dst32 rq.tos = some nh := by
                      rw [← hred_was]; exact hhop_case
                    obtain ⟨_, paths_e, hcache_e, hpaths_e⟩ :=
                      firstHop4_of_hop4For_evict c e4 e6 g4 g6 rs rd rt rg q.paths hp_was
                        src32 dst32 rq.tos hne_r nh hhop_was
                    exact ⟨paths_e, hcache_e, by rw [hred_now]; exact hpaths_e,
                      fun f hf => by rw [hqnil] at hf; cases hf⟩
                let s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { s with host := host_new }
                let fr : StackBoundary.Frame :=
                  ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
                have hnh_eq : addrOf hd.requested.next_hop = natBytes 4 nh.val := by
                  simp [hd, addrOf, u32_to_be_bytes_wire]
                have hkey_eq : sendKey (sendOf rq (wire (out.val.drop 20))) =
                    ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ := by
                  simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                    RfcFormIpReading.ipAddrOf, ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire]
                have hsendable : Ipv4Sendable (hostOf c e4 e6 g4 g6) q.paths 0
                    (sendOf rq (wire (out.val.drop 20))) (natBytes 4 nh.val) dg paths_fin :=
                  ⟨hbuilt, hkey_eq ▸ hfh_nh, hkey_eq ▸ hcache_fin, fun h => by simp [hostOf, RfcFormIpReading.ipHostOf] at h⟩
                have hfit : dg.header.totalLength.toNat ≤
                    Whole.sendLimit4 (hostOf c e4 e6 g4 g6) q.paths q.pmtu4 (sendOf rq (wire (out.val.drop 20))) := by
                  rw [currentLimit, htot, hout_val]
                  have payloadFits : rq.payload.val ≤ most4.val := Nat.le_of_not_lt hbig
                  omega
                have huniq' : Ipv4IdentificationUnique (hostOf c e4 e6 g4 g6).mdl (q.sent4 ++ [(t, dg)]) :=
                  id_unique_append_atomic _ t (hostOf_mdl_pos c e4 e6 g4 g6) q.sent4 dg hinv.sent4Atomic hdg_at
                let q' : Whole.State := { q with paths := paths_fin, sent4 := q.sent4 ++ [(t, dg)] }
                have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
                    (.send4 t 0 (sendOf rq (wire (out.val.drop 20))) (.sent (natBytes 4 nh.val) [dg]) [fr] .sent) q' := by
                  refine ⟨(by intro h; cases h), paths_fin, ⟨dg, hsendable, Or.inl ⟨hfit, rfl⟩⟩,
                    ⟨rfl, by simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, forall_eq]
                             exact ⟨hnh_eq, henc, by simp [fr, hostOf, RfcFormIpReading.ipHostOf, hlen', hle_mtu],
                               by simp [fr, hd, htos]⟩⟩,
                    rfl, huniq', rfl⟩
                have hinv' : IpInv mem c e4 e6 g4 g6 s' q' :=
                  { memLaws := hinv.memLaws, cfgEq := hcfg'.trans hinv.cfgEq, cfgOk := hinv.cfgOk,
                    pmax := by
                      simpa only [s', hpmax', IpLayerPmtu.hostMtu6, hlinkMtu', hcfg',
                        q', Whole.State.cfg6, HostConfig.withLinkMtu6] using hinv.pmax,
                    addr4 := by
                      obtain ⟨s4', hs4', hle4', heq4'⟩ := hinv.addr4
                      exact ⟨s4', by simp only [s', hv4']; exact hs4',
                        by simp only [s', hv4l']; exact hle4', by simp only [s', hv4l']; exact heq4'⟩,
                    addr6 := by
                      obtain ⟨s6', hs6', hle6', heq6'⟩ := hinv.addr6
                      exact ⟨s6', by simp only [s', hv6']; exact hs6',
                        by simp only [s', hv6l']; exact hle6', by simp only [s', hv6l']; exact heq6'⟩,
                    groups4 := by rw [show s'.host = host_new from rfl, hframe']; exact hinv.groups4,
                    groups6 := by rw [show s'.host = host_new from rfl, hframe']; exact hinv.groups6,
                    last4 := hlast4', last4Redir := hlast4Redir', last4Source := hlast4Src',
                    last6 := by simp only [s', hl6']; exact hinv.last6,
                    reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok,
                    owed := by simp only [s', hicmp']; exact hinv.owed,
                    icmpCountHalf := by simp only [s', hicmp']; exact hinv.icmpCountHalf,
                    icmpSize := by simp only [s', hicmp']; exact hinv.icmpSize,
                    owedOk := howedOk_fin,
                    limit := by simp only [s', hlim']; exact hinv.limit,
                    limit4 := by simp only [s', hlim4']; exact hinv.limit4,
                    limitNow := by simp only [s', hlim']; have := hinv.limitNow; omega,
                    paths := hpaths_fin,
                    sent4Atomic := fun p hp => by
                      simp only [q', List.mem_append, List.mem_singleton] at hp
                      rcases hp with hm | rfl
                      · exact hinv.sent4Atomic p hm
                      · exact hdg_at,
                   
                    heldNone := hinv.heldNone, holdNone := hinv.holdNone,
                    defaults := ⟨hinv.defaults.1, by simp only [s', hhost_r4]; exact hinv.defaults.2.1,
                      by simp only [s', hhost_r6]; exact hinv.defaults.2.2⟩,
                    frozen := hinv.frozen_of rfl rfl rfl (by simp only [s', hicmp']) rfl,
                    sound := hinv.sound, v4Live := hinv.v4Live,
                    -- NOT PROVED: the clock moved; expired PMTU entries leave the readings, but
                    -- `.send4` keeps every PMTU record and the IPv4 cache.
                    -- RULING calls.md #3 (2026-12-03): keep native PMTU expiry (Linux = RFC 1191 6.3 / RFC 8201 5.3). Expiry is the spec's increase step; IpInv must let path-MTU records expire across clock moves; config premise path_mtu_expiry_ms >= 300000; spec stamps tooBigAt only on a decrease (witness run first).
                    pmtu := sorry,
                    -- RULING calls.md #3 (2026-12-03): keep native PMTU expiry (Linux = RFC 1191 6.3 / RFC 8201 5.3). Expiry is the spec's increase step; IpInv must let path-MTU records expire across clock moves; config premise path_mtu_expiry_ms >= 300000; spec stamps tooBigAt only on a decrease (witness run first).
                    pmtu4 := sorry,
                    acquiring4 := by simpa only [s', q', hacquiring'] using hinv.acquiring4 }
                exact ⟨s', out', .send4 t 0 (sendOf rq (wire (out.val.drop 20))) (.sent (natBytes 4 nh.val) [dg]) [fr] .sent,
                  q', hwrap, hlen', hdrop', hstep, rfl, rfl, rfl, rfl, rfl, hnow_ge, by simp [s', hicmp'], rfl, rfl, hinv'⟩
              · have hbuf_max : 20 + (List.replicate rq.payload.val (0 : UInt8)).length ≤ Usize.max := by
                  rw [List.length_replicate]
                  have h65u : (65535#usize : Usize).val ≤ Usize.max := by scalar_tac
                  change 65535 ≤ Usize.max at h65u
                  omega
                let buf := mkBuf 20 (List.replicate rq.payload.val 0) hbuf_max
                obtain ⟨_, dg, _, _, _, _, htot, _, _, hbuilt_buf⟩ :=
                  ipv4_built_of_write c e4 e6 g4 g6 hinv.cfgOk rq sa da buf 0 hsrc_eq hdst_eq
                    (by rw [mkBuf_length, List.length_replicate]; omega)
                    (by rw [mkBuf_length, List.length_replicate]; omega)
                    httl_nz hsrc_ok hdst0 hdst_nlb
                have hdrop_buf : wire (buf.val.drop 20) = List.replicate rq.payload.val 0 := by
                  rw [wire_drop]; exact mkBuf_drop 20 _ _
                rw [hdrop_buf] at hbuilt_buf
                have hnh_eq : addrOf hd.requested.next_hop = natBytes 4 nh.val := by
                  simp [hd, addrOf, u32_to_be_bytes_wire]
                have hkey_eq : sendKey (sendOf rq (List.replicate rq.payload.val 0)) =
                    ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ := by
                  simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                    RfcFormIpReading.ipAddrOf, ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire]
                have hby_eq : hd.requested.bytes.val = dg.header.totalLength.toNat := by
                  rw [htot, mkBuf_length, List.length_replicate]
                  simp [hd, bytes4]
                intro t why
                refine ⟨.send4Unsent t 0 (sendOf rq (List.replicate rq.payload.val 0))
                    (sendRefusalOf why) (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val,
                  ⟨rfl, rfl, by rw [hnh_eq, hkey_eq]; exact hfh_nh,
                    ⟨dg, hbuilt_buf, hby_eq, rfl⟩, rfl⟩,
                  rfl, rfl, rfl, rfl, rfl⟩
      -- Dispatch on `src32 / 2^24 = 0` vs `≠ 0`:
      have hnh4_spec : Host.next_hop4_for mem s.host src32 dst32 rq.tos =
          ok ((hop4For c e4 (redirOf s.host) src32 dst32 rq.tos).map
            (fun y => .V4 (core.num.U32.to_be_bytes y))) := by
        obtain ⟨r, hr, hrv⟩ := ok_of_spec (next_hop4_for_spec mem s.host s4 hs4 hs4le hinv.defaults.2.1 src32 dst32 rq.tos)
        rw [hcfg, hs4eq] at hrv; rw [hr, hrv]
      by_cases hs0 : src32.val / 2 ^ 24 = 0
      · have heq0 : s24 = 0#u32 := UScalar.eq_of_val_eq (by rw [hs24v, hs0]; rfl)
        by_cases hinit : boot4 = true
        · have hboot : rq.initializing = true ∧ rq.protocol.val = 17 ∧
              src32.val = 0 ∧ dst32.val = 4294967295 := by
            simp only [boot4, Bool.and_eq_true, decide_eq_true_eq] at hinit
            obtain ⟨⟨⟨hi, hp⟩, hs⟩, hd⟩ := hinit
            refine ⟨hi, by rw [hp]; unfold UDP; rfl, by rw [hs]; rfl, by rw [hd]; rfl⟩
          obtain ⟨o, ho, hrest⟩ := hbody4 _ (Or.inl ⟨hs0, hboot⟩) hnh4_spec
          refine ⟨o, ?_, hrest⟩
          rw [hhf_v4]; simp only [httl0, ↓reduceIte, hs24, bind_ok, heq0, hinit]; exact ho
        · have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
            rw [hhf_v4]; simp only [httl0, ↓reduceIte, hs24, bind_ok, heq0, hinit, Bool.false_eq_true]
          refine ⟨.Never .Arguments, hhf, (fun _ h => by cases h), (fun h => by cases h), ?_⟩
          intro f hf; injection hf with hf; subst hf
          exact mkNever4Arg (fun ⟨dg, hb⟩ => by
            have hdg_src : dg.header.src.toNat = src32.val := by
              have h1 : dg.header.src = addr4 (wire sa.val) := by
                simpa [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire] using hb.2.2.2.1
              rw [← u32_from_be_bytes_wire sa, addr4_natBytes] at h1
              exact congrArg BitVec.toNat h1
            have htn : v4IsThisNetwork dg.header.src := by unfold v4IsThisNetwork; rw [hdg_src]; omega
            rcases hb.may_send.2.1 with ⟨_, hnt, _⟩ | ⟨hi, hs00, hlb, hp17⟩
            · exact hnt htn
            · have hdg_dst : dg.header.dst.toNat = dst32.val := by
                have h1 : dg.header.dst = addr4 (wire da.val) := by
                  simpa [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf,
                    ipWire_eq_wire] using hb.2.2.2.2.1
                rw [← u32_from_be_bytes_wire da, addr4_natBytes] at h1
                exact congrArg BitVec.toNat h1
              have hproto : dg.header.protocol.toNat = rq.protocol.val := by
                simpa [sendOf, RfcFormIpReading.ipSendOf] using hb.2.2.2.2.2.1
              unfold v4IsLimitedBroadcast at hlb
              apply hinit
              simp only [boot4, Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨⟨⟨hi, ?_⟩, ?_⟩, ?_⟩
              · unfold UDP; exact UScalar.eq_of_val_eq (by rw [← hproto, hp17]; rfl)
              · exact UScalar.eq_of_val_eq (by rw [← hdg_src, hs00]; rfl)
              · exact UScalar.eq_of_val_eq (by rw [← hdg_dst, hlb]; rfl))
      · have hne0 : s24 ≠ 0#u32 := by intro h; exact hs0 (by rw [← hs24v, h]; rfl)
        by_cases hheld : e4.any (fun e => e.address == src32) = true
        · have hcache_or_nh :
              (match s.host.last4.2 with
               | none => Host.next_hop4_for mem s.host src32 dst32 rq.tos
               | some nh =>
                 if s.host.last4.1 = dst32 then do
                   let a ← fictionet_core.addresses.Address.v4 nh
                   ok (some a)
                 else Host.next_hop4_for mem s.host src32 dst32 rq.tos) =
              ok ((hop4For c e4 (redirOf s.host) src32 dst32 rq.tos).map
                (fun y => .V4 (core.num.U32.to_be_bytes y))) := by
            rcases hl4 : s.host.last4 with ⟨ld, lo⟩
            cases lo with
            | none => exact hnh4_spec
            | some nh0 =>
              dsimp only
              by_cases hhit : ld = dst32
              · subst hhit
                obtain ⟨hred_f, hhop_eq⟩ := hinv.last4 dst32 nh0 hl4
                have hheld_dec : e4.any (fun e => decide (e.address = src32)) = true := by
                  simpa [beq_iff_eq] using hheld
                have hred_none : redirOf s.host = none := by simp [redirOf, hred_f]
                rw [hred_none, hhop_eq src32 rq.tos hs0 hheld_dec]
                simp only [↓reduceIte, (addrOf_v4 nh0).1, bind_ok, Option.map_some]
              · simp only [hhit, ↓reduceIte]; exact hnh4_spec
          obtain ⟨o, ho, hrest⟩ := hbody4 _ (Or.inr ⟨hs0, hheld⟩) hcache_or_nh
          refine ⟨o, ?_, hrest⟩
          rw [hhf_v4]; simp only [httl0, ↓reduceIte, hs24, bind_ok, hne0, hholds4, hheld]; exact ho
        · have hheld_f : e4.any (fun e => e.address == src32) = false :=
            Bool.eq_false_iff.mpr hheld
          have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
            rw [hhf_v4]; simp only [httl0, ↓reduceIte, hs24, bind_ok, hne0, hholds4, hheld_f, Bool.false_eq_true]
          refine ⟨.Never .Arguments, hhf, (fun _ h => by cases h), (fun h => by cases h), ?_⟩
          intro f hf; injection hf with hf; subst hf
          exact mkNever4Arg (fun ⟨dg, hb⟩ => by
            have hdg_src : dg.header.src.toNat = src32.val := by
              have h1 : dg.header.src = addr4 (wire sa.val) := by
                simpa [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire] using hb.2.2.2.1
              rw [← u32_from_be_bytes_wire sa, addr4_natBytes] at h1
              exact congrArg BitVec.toNat h1
            rcases hb.may_send.2.1 with ⟨hown, _⟩ | ⟨_, hs00, _⟩
            · simp only [hostAddresses, hostOf_local4, hdg_src, List.any_eq_true, beq_iff_eq] at hown
              obtain ⟨e, he, heq⟩ := hown
              have hval_eq := natBytes4_inj src32.val e.address.val (u32_lt _) (u32_lt _) heq
              apply hheld
              simp only [List.any_eq_true, beq_iff_eq]
              exact ⟨e, he, UScalar.eq_of_val_eq hval_eq.symm⟩
            · rw [hdg_src] at hs00; omega)

private theorem ipv6_built_bytes_ge (cfg : HostConfig) (req : Send) (fr : StackBoundary.Frame)
    (hbf : Ipv6Built cfg req fr) :
    40 + req.payload.length ≤ fr.bytes.length := by
  obtain ⟨pk, off, henc', _, htail', _, _, _, _, _, _, hbody', _⟩ := hbf.2.2.2.2
  have hmean := henc'.2.2.1
  have hbl := henc'.2.1
  have hoff_ge : 40 ≤ off :=
    (ipv6_encodes_tail_props _ pk fr.bytes req.protocol off henc' htail').1
  have hbody_le : pk.body.length ≤ fr.bytes.length - off := by
    unfold ipv6Meaning at hmean
    have hcond : fr.bytes.length ≥ 40 ∧ fr.bytes.length ≥ 40 + v6PacketPayloadLength fr.bytes ∧
        v6Version fr.bytes = 6 := by
      by_contra hc; simp [hc] at hmean
    simp only [hcond, and_self, ↓reduceIte] at hmean
    cases hw' : (ipv6Walk (protocolConfig6 cfg) fr.bytes).result with
    | error e => simp [hw'] at hmean
    | ok t' =>
      simp only [hw', Option.some.injEq] at hmean
      have ht' : t' = .upper req.protocol off :=
        (congrArg Ipv6Packet.tail hmean).trans htail'
      subst ht'
      have hbeq : pk.body = slice fr.bytes off (40 + v6PacketPayloadLength fr.bytes - off) :=
        (congrArg Ipv6Packet.body hmean).symm
      rw [hbeq]; simp [slice, hbl]
  rw [hbody'] at hbody_le
  omega

private theorem header_spec_v6_now {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (sa da : Std.Array U8 16#usize) (nh : U128) (paths' : HostPaths)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hsrc_eq : rq.source = .V6 sa) (hdst_eq : rq.destination = .V6 da)
    (hp0 : rq.protocol.val ≠ 0) (hp43 : rq.protocol.val ≠ 43)
    (hp44 : rq.protocol.val ≠ 44) (hp46 : rq.protocol.val ≠ 46)
    (hp50 : rq.protocol.val ≠ 50) (hp51 : rq.protocol.val ≠ 51)
    (hp59 : rq.protocol.val ≠ 59) (hp60 : rq.protocol.val ≠ 60)
    (hd0 : (core.num.U128.from_be_bytes da).val ≠ 0)
    (hd1 : (core.num.U128.from_be_bytes da).val ≠ 1)
    (hdmc : (core.num.U128.from_be_bytes da).val / 2 ^ 120 = 255 →
      (core.num.U128.from_be_bytes da).val / 2 ^ 112 % 16 ≠ 0)
    (hs1 : (core.num.U128.from_be_bytes sa).val ≠ 1)
    (hsmc : (core.num.U128.from_be_bytes sa).val / 2 ^ 120 ≠ 255)
    (hs_ok : ((core.num.U128.from_be_bytes sa).val = 0 ∧ Initialization6Send (sendOf rq []) = true) ∨
      ((core.num.U128.from_be_bytes sa).val ≠ 0 ∧
        e6.any (fun e => e.address == core.num.U128.from_be_bytes sa) = true))
    (hfh_nh : FirstHop (hostOf c e4 e6 g4 g6) q.paths
      ⟨true, wire sa.val, natBytes 16 (core.num.U128.from_be_bytes da).val, rq.tos.val⟩
      (natBytes 16 nh.val))
    (hcache' : CacheAfterSend (hostOf c e4 e6 g4 g6) q.paths
      ⟨true, wire sa.val, natBytes 16 (core.num.U128.from_be_bytes da).val, rq.tos.val⟩
      (natBytes 16 nh.val) paths')
    (hpaths' : PathsInv c (redirOf s.host) paths')
    (hstep1 : Host.header_for mem s.host rq =
      (if rq.payload > s.host.payload_max.2 then
         ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.TooLarge)
       else do
         let i1 ← fictionet_interface_datagrams.length v6.HEADER
         let i2 ← i1 + rq.payload
         ok (fictionet_core.layer.Sending.Now
           { len := v6.HEADER,
             requested := ({ next_hop := fictionet_core.addresses.Address.V6 (core.num.U128.to_be_bytes nh), bytes := i2, tos := rq.tos } : fictionet_interface_packets.Frame U32),
             least := 0#usize })))
    (hbig : ¬ rq.payload > s.host.payload_max.2)
    (hfit : rq.payload.val + 40 ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
      (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
      ⟨true, wire sa.val, natBytes 16 (core.num.U128.from_be_bytes da).val, rq.tos.val⟩)) :
    HeaderSpecProp mem c e4 e6 g4 g6 s q rq := by
  unfold HeaderSpecProp Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
  obtain ⟨hmtu_lo, _⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  have hmost6_val := hinv.pmax.2.1
  have hle_pay : rq.payload.val ≤ 65535 := by
    have : rq.payload.val ≤ s.host.payload_max.2.val := by scalar_tac
    omega
  have hv6_send : (sendOf rq (List.replicate rq.payload.val 0)).ipv6 = true := by
    simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq]
  have hhdr6 : v6.HEADER = 40#usize := by
    unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl
  obtain ⟨hlu, hluv⟩ := length_u32_ok 40#usize (by scalar_tac)
  have hadd_spec : (UScalar.cast .U32 40#usize : U32) + rq.payload ⦃ x => x.val = 40 + rq.payload.val ⦄ := by
    step as ⟨x, hx⟩; rw [hx, hluv]; rfl
  obtain ⟨bytes6, hadd, hbytes6_val⟩ := ok_of_spec hadd_spec
  let hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32) :=
    ⟨40#usize, ⟨.V6 (core.num.U128.to_be_bytes nh), bytes6, rq.tos⟩, 0#usize⟩
  have hhf : Host.header_for mem s.host rq = ok (.Now hd) := by
    rw [hstep1]; simp only [hbig, ↓reduceIte, hhdr6, hlu, hadd, bind_ok, hd]
  refine ⟨.Now hd, hhf, ?_, (fun h => by cases h), (fun _ h => by cases h)⟩
  intro hd' heq; injection heq with heq; subst heq
  refine ⟨by simp [hd]; omega, rfl, by simp [hd, hbytes6_val], ?_, ?_⟩
  · intro now t out hout_len
    have hout_val : out.length = 40 + rq.payload.val := by simpa [hd, hbytes6_val] using hout_len
    have h40 : 40 ≤ out.length := by omega
    have hle_mtu6 : out.length ≤ (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 := by omega
    obtain ⟨out', hw, hlen', hdrop', hsrc6, hdst6, htc6, hnh6_w, hbuilt⟩ :=
      ipv6_built_of_write c e4 e6 g4 g6 rq sa da nh out hsrc_eq hdst_eq
        h40 (by omega) hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 (fun ⟨a, b⟩ => hdmc a b) hs1 hsmc hs_ok
    obtain ⟨eff, last6_new, hwrap, heff_ge, hlast6_inv⟩ :=
      wrap6_no_routes mem c e4 e6 g4 g6 s q rq sa da now out out' hinv hsrc_eq hdst_eq hw
    let s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
      { s with host := { s.host with now := eff, last6 := last6_new } }
    let fr : StackBoundary.Frame :=
      ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
    have hfr_eq : fr = ⟨natBytes 16 nh.val, wire out'.val, rq.tos.val⟩ := by
      simp [fr, hd, addrOf, u128_to_be_bytes_wire]
    have hkey_eq : (⟨true, source6 fr.bytes, destination6 fr.bytes, trafficClass6 fr.bytes⟩ : PathKey) =
        ⟨true, wire sa.val, natBytes 16 (core.num.U128.from_be_bytes da).val, rq.tos.val⟩ := by
      simp [fr, hsrc6, hdst6, htc6, ← u128_from_be_bytes_wire]
    have hfr_len : fr.bytes.length = out.length := by
      simp only [fr, wire_length]; exact hlen'
    have hhands : HandsLink6 (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths t fr paths' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hkey_eq, hfr_eq, Whole.firstHop_cfg6]; exact hfh_nh
      · rw [hkey_eq, hfr_eq]; exact hcache'
      · left; rw [hkey_eq, hfr_len]; omega
      · rw [hfr_len]; exact hle_mtu6
      · simp [fr, hd, htc6]
    have hnofrag : chainHasFragment (v6NextHeader fr.bytes) (v6Payload fr.bytes) = false := by
      simp only [fr, hnh6_w]
      exact chainHasFragment_nonext _ _ hp0 hp43 hp44 hp51 hp60
    let q' : Whole.State :=
      { q with paths := paths', sent6 := q.sent6 ++ [(source6 fr.bytes, destination6 fr.bytes)] }
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.send6 t (sendOf rq (wire (out.val.drop 40))) [fr] .sent) q' := by
      refine ⟨by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq], (by intro h; cases h),
        Or.inl ⟨by simp, rfl⟩,
        (fun _ _ => Or.inl ⟨rfl, by simp, fun x hx => by simp at hx; subst hx; exact hnofrag⟩),
        (fun _ _ x hx => by simp at hx; subst hx; exact hnofrag),
        paths', q.sent6Frag, Or.inr (Or.inl ⟨fr, rfl, by rw [hfr_eq]; exact hbuilt, hhands, rfl⟩), rfl⟩
    have hinv' : IpInv mem c e4 e6 g4 g6 s' q' :=
      { hinv with
        last6 := hlast6_inv,
        limitNow := by show s.host.limit.last.val ≤ eff.val; have := hinv.limitNow; omega,
        paths := hpaths', frozen := hinv.frozen_of rfl rfl rfl rfl rfl,
        -- NOT PROVED: the clock moved to `eff`; IPv6 PMTU entries that expired in between
        -- (native expiry, `holds6`) leave `live6`, but `.send6` keeps every PMTU record.
        -- RULING calls.md #3 (2026-12-03): keep native PMTU expiry (Linux = RFC 1191 6.3 / RFC 8201 5.3). Expiry is the spec's increase step; IpInv must let path-MTU records expire across clock moves; config premise path_mtu_expiry_ms >= 300000; spec stamps tooBigAt only on a decrease (witness run first).
        pmtu := sorry,
        -- NOT PROVED: likewise an expired IPv4 entry leaves `ipv4CacheOf`, but `.send6` keeps `pmtu4`.
        -- RULING calls.md #3 (2026-12-03): keep native PMTU expiry (Linux = RFC 1191 6.3 / RFC 8201 5.3). Expiry is the spec's increase step; IpInv must let path-MTU records expire across clock moves; config premise path_mtu_expiry_ms >= 300000; spec stamps tooBigAt only on a decrease (witness run first).
        pmtu4 := sorry }
    exact ⟨s', out', .send6 t (sendOf rq (wire (out.val.drop 40))) [fr] .sent, q',
      hwrap, hlen', hdrop', hstep, rfl, rfl, rfl, rfl, rfl, heff_ge, rfl, rfl, rfl, hinv'⟩
  · have hbuf_max : 40 + (List.replicate rq.payload.val (0 : UInt8)).length ≤ Usize.max := by
      rw [List.length_replicate]
      have h65u : (65575#usize : Usize).val ≤ Usize.max := by scalar_tac
      change 65575 ≤ Usize.max at h65u
      omega
    let buf := mkBuf 40 (List.replicate rq.payload.val 0) hbuf_max
    obtain ⟨out', _, hlen', _, _, _, _, _, hbuilt_buf⟩ :=
      ipv6_built_of_write c e4 e6 g4 g6 rq sa da nh buf hsrc_eq hdst_eq
        (by rw [mkBuf_length, List.length_replicate]; omega)
        (by rw [mkBuf_length, List.length_replicate]; omega)
        hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 (fun ⟨a, b⟩ => hdmc a b) hs1 hsmc hs_ok
    have hdrop_buf : wire (buf.val.drop 40) = List.replicate rq.payload.val 0 := by
      rw [wire_drop]; exact mkBuf_drop 40 _ _
    rw [hdrop_buf] at hbuilt_buf
    have hnh_eq : addrOf hd.requested.next_hop = natBytes 16 nh.val := by
      simp [hd, addrOf, u128_to_be_bytes_wire]
    have hkey_eq : sendKey (sendOf rq (List.replicate rq.payload.val 0)) =
        ⟨true, wire sa.val, natBytes 16 (core.num.U128.from_be_bytes da).val, rq.tos.val⟩ := by
      simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
        RfcFormIpReading.ipAddrOf, ipWire_eq_wire, ← u128_from_be_bytes_wire]
    have hby_eq : hd.requested.bytes.val = (wire out'.val).length := by
      rw [wire_length, show out'.val.length = out'.length from rfl, hlen', mkBuf_length,
        List.length_replicate]
      simp [hd, hbytes6_val]
    intro t why
    refine ⟨.send6Unsent t (sendOf rq (List.replicate rq.payload.val 0))
        (sendRefusalOf why) (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val,
      ⟨hv6_send, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩,
        fun _ _ => Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))),
        by rw [hnh_eq, hkey_eq]; exact hfh_nh,
        ⟨⟨natBytes 16 nh.val, wire out'.val, rq.tos.val⟩, hbuilt_buf, hby_eq, rfl⟩, rfl⟩,
      rfl, rfl, rfl, rfl, rfl⟩

private theorem header_spec_v6 {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (da : Std.Array U8 16#usize)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (hdst_eq : rq.destination = .V6 da) :
    HeaderSpecProp mem c e4 e6 g4 g6 s q rq := by
  unfold HeaderSpecProp Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := hinv.addr6
  obtain ⟨hmtu_lo, hmtu_hi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  have hcfg := hinv.cfgEq
  have hpmax := hinv.pmax
  have mkNever6Arg : ∀ (hv6 : (sendOf rq (List.replicate rq.payload.val 0)).ipv6 = true)
      (hbad : ¬ ∃ fr, Ipv6Built (hostOf c e4 e6 g4 g6) (sendOf rq (List.replicate rq.payload.val 0)) fr) (t : Nat),
      ∃ e, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e =
          [.send (sendOf rq (List.replicate rq.payload.val 0))] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [.refused .arguments] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = none := by
    intro hv6 hbad t
    refine ⟨.send6 t (sendOf rq (List.replicate rq.payload.val 0)) [] (.refused .arguments),
      ⟨hv6, (by intro h; cases h), Or.inr ⟨rfl, Or.inl ⟨rfl, hbad⟩⟩,
        (fun _ _ => Or.inr (Or.inl ⟨rfl, rfl⟩)), (fun _ _ _ hf => by cases hf),
        q.paths, q.sent6Frag, Or.inl ⟨rfl, rfl, rfl⟩, by cases q; simp⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  set dst128 := core.num.U128.from_be_bytes da
  let boot6 : Bool := Initialization6Send (sendOf rq [])
  have hinit6 : ∀ r : fictionet_interface_datagrams.IpSend U32 Unit,
      r.initializing = rq.initializing → r.protocol = rq.protocol → r.hop_limit = rq.hop_limit →
      initialization6 r dst128 = ok boot6 :=
    fun r a b c => initialization6_eq rq r da [] hdst_eq a b c
  have hv6_send : (sendOf rq (List.replicate rq.payload.val 0)).ipv6 = true := by
    simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq]
  let most6 : U32 := s.host.payload_max.2
  have hmost6_val : most6.val = min ((q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 - 40) 65535 := hpmax.2.1
  cases hsrc_eq : rq.source with
  | V4 sa =>
    have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
      unfold Host.header_for Host.hop6_for Host.route6_for
      rw [hdst_eq]; dsimp only; simp only [lift, bind_ok]
      rw [hsrc_eq]; simp only [bind_ok]
    refine ⟨.Never .Arguments, hhf, (fun _ h => by cases h), (fun h => by cases h), ?_⟩
    intro f hf; injection hf with hf; subst hf
    exact mkNever6Arg hv6_send (fun ⟨_, hb⟩ => by
      have hlen := hb.2.1
      change (addrOf rq.source).length = 16 at hlen
      rw [hsrc_eq] at hlen
      change (wire sa.val).length = 16 at hlen
      rw [wire_length] at hlen
      have hsl : sa.val.length = 4 := by simp
      omega)
  | V6 sa =>
    set src128 := core.num.U128.from_be_bytes sa
    -- Protocol check (0, 43, 44, 46, 50, 51, 59, 60) — including RSVP 46!
    by_cases hbadp : rq.protocol.val = 0 ∨ rq.protocol.val = 43 ∨ rq.protocol.val = 44 ∨
        rq.protocol.val = 46 ∨ rq.protocol.val = 50 ∨ rq.protocol.val = 51 ∨
        rq.protocol.val = 59 ∨ rq.protocol.val = 60
    · have hhop6_err : Host.route6_for mem s.host { rq with destination := .V6 da, options := () } dst128 =
          ok (.Err (.Never .Arguments)) := by
        unfold Host.route6_for
        dsimp only; rw [hsrc_eq]; dsimp only
        rcases hbadp with e | e | e | e | e | e | e | e
        · have he : rq.protocol = (0#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [e]; rfl); rw [he]; simp only [bind_ok, ↓reduceIte]
        · have he : rq.protocol = (43#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [e]; rfl); rw [he]; simp only [bind_ok, ↓reduceIte]
        · have he : rq.protocol = (44#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [e]; rfl); rw [he]; simp only [bind_ok, ↓reduceIte]
        · have he : rq.protocol = (46#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [e]; rfl); rw [he]; simp only [bind_ok, ↓reduceIte]
        · have he : rq.protocol = (50#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [e]; rfl); rw [he]; simp only [bind_ok, ↓reduceIte]
        · have he : rq.protocol = (51#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [e]; rfl); rw [he]; simp only [bind_ok, ↓reduceIte]
        · have he : rq.protocol = (59#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [e]; rfl); rw [he]; simp only [bind_ok, ↓reduceIte]
        · have he : rq.protocol = (60#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [e]; rfl); rw [he]; simp only [bind_ok, ↓reduceIte]
      have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
        unfold Host.header_for
        rw [hdst_eq]; dsimp only; simp only [lift, bind_ok]
        rw [hop6_for_err _ _ _ _ _ hhop6_err]; simp only [bind_ok]
      refine ⟨.Never .Arguments, hhf, (fun _ h => by cases h), (fun h => by cases h), ?_⟩
      intro f hf; injection hf with hf; subst hf
      exact mkNever6Arg hv6_send (fun ⟨fr, hb⟩ => by
        obtain ⟨pk, off, henc, _, htail, _, hexts_nil, _⟩ := hb.2.2.2.2
        rcases hbadp with e | e | e | e | e | e | e | e
        · have hne := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).2; simp_all
        · have hne := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).2; simp_all
        · have hne := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).2; simp_all
        · -- RSVP (protocol 46): `Ipv6Encodes` requires Hop-by-Hop Router Alert, but `pk.exts = []`!
          have hrsvp := henc.2.2.2.2.1 off (by simpa [e, sendOf, RfcFormIpReading.ipSendOf] using htail)
          have hnil : pk.exts = [] := (hexts_nil rfl).1
          obtain ⟨ext, hext, _⟩ := hrsvp
          rw [hnil] at hext; cases hext
        · have hne := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).2; simp_all
        · have hne := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).2; simp_all
        · have hne := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).2; simp_all
        · have hne := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).2; simp_all)
    · push Not at hbadp
      obtain ⟨hp0, hp43, hp44, hp46, hp50, hp51, hp59, hp60⟩ := hbadp
      have hne0p : rq.protocol ≠ 0#u8 := fun e => hp0 (by rw [e]; rfl)
      have hne43p : rq.protocol ≠ 43#u8 := fun e => hp43 (by rw [e]; rfl)
      have hne44p : rq.protocol ≠ 44#u8 := fun e => hp44 (by rw [e]; rfl)
      have hne46p : rq.protocol ≠ 46#u8 := fun e => hp46 (by rw [e]; rfl)
      have hne50p : rq.protocol ≠ 50#u8 := fun e => hp50 (by rw [e]; rfl)
      have hne51p : rq.protocol ≠ 51#u8 := fun e => hp51 (by rw [e]; rfl)
      have hne59p : rq.protocol ≠ 59#u8 := fun e => hp59 (by rw [e]; rfl)
      have hne60p : rq.protocol ≠ 60#u8 := fun e => hp60 (by rw [e]; rfl)
      obtain ⟨d112, hd112, hd112v⟩ := ok_of_spec (show dst128 >>> 112#i32 ⦃ r => r.val = dst128.val / 2 ^ 112 ⦄ by
        step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
      obtain ⟨d120, hd120, hd120v⟩ := ok_of_spec (show dst128 >>> 120#i32 ⦃ r => r.val = dst128.val / 2 ^ 120 ⦄ by
        step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
      obtain ⟨s120, hs120, hs120v⟩ := ok_of_spec (show src128 >>> 120#i32 ⦃ r => r.val = src128.val / 2 ^ 120 ⦄ by
        step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
      let scope : U8 := UScalar.cast .U8 d112 &&& 15#u8
      have hscope_val : scope.val = (dst128.val / 2 ^ 112) % 16 := by
        simp only [scope, UScalar.val_and, UScalar.cast_val_eq, hd112v]
        have h15 : (15#u8 : U8).val = 2 ^ 4 - 1 := rfl
        rw [h15, Nat.and_two_pow_sub_one_eq_mod]
        change (dst128.val / 2 ^ 112 % 256) % 16 = _
        omega
      have hhop6_step :
          Host.route6_for mem s.host { rq with destination := .V6 da, options := () } dst128 =
          ((if ((dst128 = 0#u128 || dst128 = 1#u128) || (d120 = 255#u128 && scope = 0#u8)) = true then
            ok (.Err (.Never .Arguments))
           else if (src128 = 1#u128 || s120 = 255#u128) = true then
            ok (.Err (.Never .Arguments))
           else if src128 = 0#u128 then
            if boot6 = true then do
              let o ← Host.next_hop6 mem s.host dst128
              ok (.Ok o)
            else ok (.Err (.Never .Arguments))
           else
            let (i4, i5, o) := s.host.last6
            match o with
            | none => do
              let b1 ← Host.holds6 mem s.host src128
              if b1 = true then do
                let o1 ← Host.next_hop6 mem s.host dst128
                ok (.Ok o1)
              else ok (.Err .Later)
            | some nh0 =>
              if (i4 = src128) && (i5 = dst128) then do
                let a ← fictionet_core.addresses.Address.v6 nh0
                ok (.Ok (some a))
              else do
                let b1 ← Host.holds6 mem s.host src128
                if b1 = true then do
                  let o1 ← Host.next_hop6 mem s.host dst128
                  ok (.Ok o1)
                else ok (.Err .Later)) :
            Result (core.result.Result (Option fictionet_core.addresses.Address)
              (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
                fictionet_interface_datagrams.SendRefusal))) := by
        unfold Host.route6_for
        dsimp only; rw [hsrc_eq]; dsimp only
        split
        · contradiction
        · contradiction
        · contradiction
        · contradiction
        · contradiction
        · contradiction
        · contradiction
        · contradiction
        · simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
          rw [hd112, hd120]; simp only [bind_ok, lift, scope]
          cases hb : ((dst128 = 0#u128 || dst128 = 1#u128) ||
              (d120 = 255#u128 && (UScalar.cast .U8 d112 &&& 15#u8) = 0#u8))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hs120]; simp only [bind_ok, hinit6]; rfl
          · simp only [↓reduceIte]
      have hd_bad_iff : ((dst128 = 0#u128 || dst128 = 1#u128) || (d120 = 255#u128 && scope = 0#u8)) = true ↔
          (dst128.val = 0 ∨ dst128.val = 1 ∨ (dst128.val / 2 ^ 120 = 255 ∧ (dst128.val / 2 ^ 112) % 16 = 0)) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ((h | h) | ⟨h1, h2⟩)
          · left; rw [h]; rfl
          · right; left; rw [h]; rfl
          · right; right; exact ⟨by rw [← hd120v, h1]; rfl, by rw [← hscope_val, h2]; rfl⟩
        · rintro (h | h | ⟨h1, h2⟩)
          · left; left; exact UScalar.eq_of_val_eq h
          · left; right; exact UScalar.eq_of_val_eq h
          · right; exact ⟨UScalar.eq_of_val_eq (by rw [hd120v, h1]; rfl),
              UScalar.eq_of_val_eq (by rw [hscope_val, h2]; rfl)⟩
      by_cases hdbad : dst128.val = 0 ∨ dst128.val = 1 ∨
          (dst128.val / 2 ^ 120 = 255 ∧ (dst128.val / 2 ^ 112) % 16 = 0)
      · have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
          unfold Host.header_for
          rw [hdst_eq]; dsimp only; simp only [lift, bind_ok]
          rw [hop6_for_err _ _ _ _ (.Never .Arguments) (by rw [hhop6_step, hd_bad_iff.mpr hdbad]; simp only [↓reduceIte])]
          simp only [bind_ok]
        refine ⟨.Never .Arguments, hhf, (fun _ h => by cases h), (fun h => by cases h), ?_⟩
        intro f hf; injection hf with hf; subst hf
        exact mkNever6Arg hv6_send (fun ⟨_, hb⟩ => by
          obtain ⟨pk, _, _, hmay, _, _, _, _, hpkd, _⟩ := hb.2.2.2.2
          have hd_nat : pk.header.dst.toNat = dst128.val := by
            have h1 : pk.header.dst = addr6 (wire da.val) := by
              simpa [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire] using hpkd
            rw [← u128_from_be_bytes_wire da, addr6_natBytes] at h1
            exact congrArg BitVec.toNat h1
          rcases hdbad with e | e | ⟨h1, h2⟩
          · exact hmay.2.2.1 (by rw [hd_nat, e]; rfl)
          · exact (hmay.2.2.2.2 rfl).2 (by rw [hd_nat, e]; rfl)
          · exact hmay.2.2.2.1 ⟨by unfold v6IsMulticast; rw [hd_nat]; exact decide_eq_true h1,
              by unfold v6MulticastScope; rw [hd_nat]; exact h2⟩)
      · have hd_cond_f : ((dst128 = 0#u128 || dst128 = 1#u128) || (d120 = 255#u128 && scope = 0#u8)) = false :=
          Bool.eq_false_iff.mpr (fun h => hdbad (hd_bad_iff.mp h))
        push Not at hdbad
        obtain ⟨hd0, hd1, hdmc⟩ := hdbad
        have hs_bad_iff : (src128 = 1#u128 || s120 = 255#u128) = true ↔
            (src128.val = 1 ∨ src128.val / 2 ^ 120 = 255) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          constructor
          · rintro (h | h)
            · left; rw [h]; rfl
            · right; rw [← hs120v, h]; rfl
          · rintro (h | h)
            · left; exact UScalar.eq_of_val_eq h
            · right; exact UScalar.eq_of_val_eq (by rw [hs120v, h]; rfl)
        by_cases hsbad : src128.val = 1 ∨ src128.val / 2 ^ 120 = 255
        · have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
            unfold Host.header_for
            rw [hdst_eq]; dsimp only; simp only [lift, bind_ok]
            rw [hop6_for_err _ _ _ _ (.Never .Arguments) (by
              rw [hhop6_step, hd_cond_f, hs_bad_iff.mpr hsbad]; simp only [Bool.false_eq_true, ↓reduceIte])]
            simp only [bind_ok]
          refine ⟨.Never .Arguments, hhf, (fun _ h => by cases h), (fun h => by cases h), ?_⟩
          intro f hf; injection hf with hf; subst hf
          exact mkNever6Arg hv6_send (fun ⟨_, hb⟩ => by
            obtain ⟨pk, _, _, hmay, _, _, _, hpks, _⟩ := hb.2.2.2.2
            have hs_nat : pk.header.src.toNat = src128.val := by
              have h1 : pk.header.src = addr6 (wire sa.val) := by
                simpa [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire] using hpks
              rw [← u128_from_be_bytes_wire sa, addr6_natBytes] at h1
              exact congrArg BitVec.toNat h1
            rcases hsbad with e | e
            · exact (hmay.2.2.2.2 rfl).1 (by rw [hs_nat, e]; rfl)
            · have hnm := hmay.2.1; unfold v6IsMulticast at hnm; rw [hs_nat, e] at hnm; cases hnm)
        · have hs_cond_f : (src128 = 1#u128 || s120 = 255#u128) = false :=
            Bool.eq_false_iff.mpr (fun h => hsbad (hs_bad_iff.mp h))
          push Not at hsbad
          obtain ⟨hs1, hsmc⟩ := hsbad
          by_cases hs0_noinit : src128 = 0#u128 ∧ boot6 = false
          · have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
              unfold Host.header_for
              rw [hdst_eq]; dsimp only; simp only [lift, bind_ok]
              rw [hop6_for_err _ _ _ _ (.Never .Arguments) (by
                rw [hhop6_step, hd_cond_f, hs_cond_f, hs0_noinit.1, hs0_noinit.2]
                simp only [Bool.false_eq_true, ↓reduceIte])]
              simp only [bind_ok]
            refine ⟨.Never .Arguments, hhf, (fun _ h => by cases h), (fun h => by cases h), ?_⟩
            intro f hf; injection hf with hf; subst hf
            exact mkNever6Arg hv6_send (fun ⟨_, hb⟩ => by
              have hu := hb.2.2.2.1
              have hun : unspecified6 (wire sa.val) = true := by
                rw [← u128_from_be_bytes_wire sa, show core.num.U128.from_be_bytes sa = 0#u128 from hs0_noinit.1]
                decide
              have := hu (by simp [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf, ipWire_eq_wire, hun])
              rw [init6_payload rq _ []] at this
              have hf : boot6 = false := hs0_noinit.2
              simp only [boot6] at hf
              rw [hf] at this; cases this)
          · -- Check whether source is unheld non-zero (`Sending.Later`)!
            by_cases hsrc_later : src128 ≠ 0#u128 ∧ e6.any (fun e => e.address == src128) = false
            · obtain ⟨hsne0, hnotheld⟩ := hsrc_later
              obtain ⟨b, hb, hbv⟩ := ok_of_spec (holds6_spec mem s.host s6 hs6 hs6le src128)
              have hb_false : b = false := by
                rw [hs6eq] at hbv; rw [hbv]
                have heq : (e6.any fun c => decide (c.address = src128)) = (e6.any fun e => e.address == src128) := by
                  apply List.any_congr rfl; intro e; by_cases h : e.address = src128 <;> simp [h]
                rw [heq]; exact hnotheld
              have hhop6_later : Host.route6_for mem s.host { rq with destination := .V6 da, options := () } dst128 =
                  ok (.Err .Later) := by
                rw [hhop6_step, hd_cond_f, hs_cond_f]
                simp only [Bool.false_eq_true, ↓reduceIte, hsne0]
                rcases hlast6_eq : s.host.last6 with ⟨lsrc, ldst, lhop⟩
                have h6_1 : s.host.last6.1 = lsrc := by rw [hlast6_eq]
                have h6_2 : s.host.last6.2.1 = ldst := by rw [hlast6_eq]
                have h6_3 : s.host.last6.2.2 = lhop := by rw [hlast6_eq]
                change (match s.host.last6.2.2 with
                  | none => do
                    let b1 ← Host.holds6 mem s.host src128
                    if b1 = true then do
                      let o1 ← Host.next_hop6 mem s.host dst128
                      ok (core.result.Result.Ok o1)
                    else ok (core.result.Result.Err fictionet_core.layer.Sending.Later)
                  | some nh0 =>
                    if ((s.host.last6.1 = src128) && (s.host.last6.2.1 = dst128)) = true then do
                      let a ← fictionet_core.addresses.Address.v6 nh0
                      ok (core.result.Result.Ok (some a))
                    else do
                      let b1 ← Host.holds6 mem s.host src128
                      if b1 = true then do
                        let o1 ← Host.next_hop6 mem s.host dst128
                        ok (core.result.Result.Ok o1)
                      else ok (core.result.Result.Err fictionet_core.layer.Sending.Later)) =
                  ok (core.result.Result.Err .Later)
                rw [h6_3, h6_1, h6_2]
                cases lhop with
                | none =>
                  rw [hb, hb_false]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
                | some nh0 =>
                  dsimp only
                  have hno_hit : ¬ (((lsrc = src128) && (ldst = dst128)) = true) := by
                    intro hhit
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hhit
                    obtain ⟨rfl, _⟩ := hhit
                    have hh := (hinv.last6 src128 ldst nh0 hlast6_eq).1
                    have hhh : e6.any (fun e => e.address == src128) = true := by
                      simpa [beq_iff_eq] using hh
                    rw [hnotheld] at hhh; cases hhh
                  rw [ite_eq_right_iff.mpr (fun h => absurd h hno_hit), hb, hb_false]
                  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
              have hhf : Host.header_for mem s.host rq = ok .Later := by
                unfold Host.header_for
                rw [hdst_eq]; dsimp only; simp only [lift, bind_ok]
                rw [hop6_for_err _ _ _ _ _ hhop6_later]; simp only [bind_ok]
              refine ⟨.Later, hhf, (fun _ h => by cases h), ?_, (fun _ h => by cases h)⟩
              intro _ now s' hwant
              unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want at hwant
              rw [hhf] at hwant
              simp only [bind_ok, ↓reduceIte] at hwant
              let eff : U64 := if ipCallNow now > s.host.now then ipCallNow now else s.host.now
              have heff_ok : (if ipCallNow now > s.host.now then ok (ipCallNow now) else ok s.host.now) = ok eff := by
                dsimp only [eff]; split_ifs <;> rfl
              have heff_val : eff.val = max (min now.val (U64.max - 1)) s.host.now.val :=
                callEff_val now s.host.now
              rw [ip_call_time_eq, bind_ok, heff_ok, bind_ok] at hwant
              obtain ⟨i, hi, hiv⟩ := ok_of_spec
                (U64.sub_spec (x := core.num.U64.MAX) (y := 1000#u64) (by decide))
              have hmax64 : core.num.U64.MAX.val = U64.max := by
                simp only [core.num.U64.MAX, U64.max, U64.numBits]; rfl
              have hi_val : i.val = U64.max - 1000 := by
                have h1000 : (1000#u64 : U64).val = 1000 := rfl
                rw [hiv.1, hmax64, h1000]
              rw [millis_eq, hi, bind_ok] at hwant
              have hwake_lt : ∀ (ww : U64), ww.val < U64.max →
                  ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem
                      { s with host := { s.host with want_wake := ww } } = ok w ∧ w.val ≠ U64.max := by
                intro ww hww
                unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
                by_cases hgt : s.host.icmp.len > 0#usize
                · exact ⟨0#u64, by simp [hgt], by simp [U64.max, U64.numBits]⟩
                · have hrw : reasm.Reassembly.wake mem s.reasm = ok s.reasm.earliest := rfl
                  simp only [hgt, ↓reduceIte, hrw, bind_ok]
                  by_cases hlt : ww < s.reasm.earliest
                  · exact ⟨ww, by simp [hlt], Nat.ne_of_lt hww⟩
                  · refine ⟨s.reasm.earliest, by simp [hlt], ?_⟩
                    have : s.reasm.earliest.val ≤ ww.val := by scalar_tac
                    omega
              by_cases hlt : eff < i
              · simp only [hlt, ↓reduceIte] at hwant
                obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
                  (U64.add_spec (x := eff) (y := 1000#u64) (by
                    have hltv : eff.val < i.val := hlt
                    have h1000 : (1000#u64 : U64).val = 1000 := rfl
                    have hmax_ge : 1000 ≤ U64.max := by simp [U64.max, U64.numBits]
                    omega))
                have hi1_val : i1.val = eff.val + 1000 := by
                  have h1000 : (1000#u64 : U64).val = 1000 := rfl
                  rw [hi1v, h1000]
                have hi1_lt : i1.val < U64.max := by
                  have hltv : eff.val < i.val := hlt
                  have hmax_ge : 1000 ≤ U64.max := by simp [U64.max, U64.numBits]
                  omega
                rw [hi1, bind_ok, ok.injEq] at hwant
                subst hwant
                refine ⟨Or.inr ⟨fun hm => by dsimp only at hm; rw [hm, hmax64] at hi1_lt; exact Nat.lt_irrefl _ hi1_lt,
                  by show max (min now.val (U64.max - 1)) s.host.now.val < i1.val; omega⟩, hwake_lt i1 hi1_lt⟩
              · simp only [hlt, ↓reduceIte, ok.injEq] at hwant
                subst hwant
                exact ⟨Or.inl rfl, hwake_lt 0#u64 (by simp [U64.max, U64.numBits])⟩
            · -- Source is valid (`0` with `initializing = true`, or held in `e6`):
              have hs_ok : (src128.val = 0 ∧ boot6 = true) ∨
                  (src128.val ≠ 0 ∧ e6.any (fun e => e.address == src128) = true) := by
                by_cases hz : src128 = 0#u128
                · left
                  have hinit : boot6 = true := by
                    cases h : boot6
                    · exact absurd ⟨hz, h⟩ hs0_noinit
                    · rfl
                  exact ⟨by rw [hz]; rfl, hinit⟩
                · right
                  have hh : e6.any (fun e => e.address == src128) = true := by
                    cases h : e6.any (fun e => e.address == src128)
                    · exact absurd ⟨hz, h⟩ hsrc_later
                    · rfl
                  exact ⟨fun e => hz (UScalar.eq_of_val_eq e), hh⟩
              obtain ⟨hop, hnh6, hhop_eq⟩ := ok_of_spec (next_hop6_spec mem s.host s6 hs6 hs6le hinv.defaults.2.2 dst128)
              rw [hcfg, hs6eq] at hhop_eq
              have hhop6_ok : Host.route6_for mem s.host { rq with destination := .V6 da, options := () } dst128 = ok (.Ok hop) := by
                rw [hhop6_step, hd_cond_f, hs_cond_f]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rcases hs_ok with ⟨hz, hinit⟩ | ⟨hnz, hheld⟩
                · have hzu : src128 = 0#u128 := UScalar.eq_of_val_eq hz
                  rw [hzu]; simp only [↓reduceIte, hinit, hnh6, bind_ok]
                · have hne : src128 ≠ 0#u128 := fun e => hnz (by rw [e]; rfl)
                  obtain ⟨b, hb, hbv⟩ := ok_of_spec (holds6_spec mem s.host s6 hs6 hs6le src128)
                  have hb_true : b = true := by
                    rw [hs6eq] at hbv; rw [hbv]
                    have heq : (e6.any fun c => decide (c.address = src128)) = (e6.any fun e => e.address == src128) := by
                      apply List.any_congr rfl; intro e; by_cases h : e.address = src128 <;> simp [h]
                    rw [heq]; exact hheld
                  simp only [hne, ↓reduceIte]
                  rcases hlast6_eq : s.host.last6 with ⟨lsrc, ldst, lhop⟩
                  have h6_1 : s.host.last6.1 = lsrc := by rw [hlast6_eq]
                  have h6_2 : s.host.last6.2.1 = ldst := by rw [hlast6_eq]
                  have h6_3 : s.host.last6.2.2 = lhop := by rw [hlast6_eq]
                  change (match s.host.last6.2.2 with
                    | none => do
                      let b1 ← Host.holds6 mem s.host src128
                      if b1 = true then do
                        let o1 ← Host.next_hop6 mem s.host dst128
                        ok (core.result.Result.Ok o1)
                      else ok (core.result.Result.Err fictionet_core.layer.Sending.Later)
                    | some nh0 =>
                      if ((s.host.last6.1 = src128) && (s.host.last6.2.1 = dst128)) = true then do
                        let a ← fictionet_core.addresses.Address.v6 nh0
                        ok (core.result.Result.Ok (some a))
                      else do
                        let b1 ← Host.holds6 mem s.host src128
                        if b1 = true then do
                          let o1 ← Host.next_hop6 mem s.host dst128
                          ok (core.result.Result.Ok o1)
                        else ok (core.result.Result.Err fictionet_core.layer.Sending.Later)) =
                    ok (core.result.Result.Ok hop)
                  rw [h6_3, h6_1, h6_2]
                  cases lhop with
                  | none =>
                    rw [hb, hb_true]; simp only [bind_ok, ↓reduceIte, hnh6]
                  | some nh0 =>
                    dsimp only
                    by_cases hhit : ((lsrc = src128) && (ldst = dst128)) = true
                    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hhit
                      obtain ⟨rfl, rfl⟩ := hhit
                      have h6eq := (hinv.last6 src128 dst128 nh0 hlast6_eq).2
                      rw [h6eq, Option.map_some] at hhop_eq
                      subst hhop_eq
                      simp only [decide_true, Bool.and_true, ↓reduceIte, (addrOf_v6 nh0).1, bind_ok]
                    · rw [ite_eq_right_iff.mpr (fun h => absurd h hhit), hb, hb_true]
                      simp only [bind_ok, ↓reduceIte, hnh6]
              have hfh6 := firstHop6_of_hop6 c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths
                (wire sa.val) dst128 rq.tos.val
              cases hhop_case : hop6Of c.gateway6 e6 dst128 with
              | none =>
                rw [hhop_case] at hhop_eq hfh6
                simp only [Option.map_none] at hhop_eq
                subst hhop_eq
                have hhf : Host.header_for mem s.host rq = ok (.Never .NoRoute) := by
                  unfold Host.header_for
                  rw [hdst_eq]; dsimp only; simp only [lift, bind_ok]
                  rw [hop6_for_none _ _ _ _ hhop6_ok]; simp only [bind_ok]
                  rcases s.host.payload_max with ⟨_, _⟩; rfl
                refine ⟨.Never .NoRoute, hhf, (fun _ h => by cases h), (fun h => by cases h), ?_⟩
                intro f hf t; injection hf with hf; subst hf
                have hno : ¬ ∃ nh, FirstHop (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths
                    (sendKey (sendOf rq (List.replicate rq.payload.val 0))) nh := by
                  simpa [Whole.firstHop_cfg6, sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                    RfcFormIpReading.ipAddrOf, ipWire_eq_wire, dst128, ← u128_from_be_bytes_wire] using hfh6
                refine ⟨.send6 t (sendOf rq (List.replicate rq.payload.val 0)) [] (.refused .noRoute),
                  ⟨hv6_send, (by intro h; cases h), Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, hno⟩)⟩,
                    (fun _ _ => Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), (fun _ _ _ hf => by cases hf),
                    q.paths, q.sent6Frag, Or.inl ⟨rfl, rfl, rfl⟩, by cases q; simp⟩,
                  rfl, rfl, rfl, rfl, rfl⟩
              | some nh =>
                rw [hhop_case] at hhop_eq hfh6
                simp only [Option.map_some] at hhop_eq
                subst hhop_eq
                obtain ⟨hfh_nh, paths', hcache', hpaths'⟩ := hfh6
                obtain ⟨r6, hr6, hr6v⟩ :=
                  payload_max6_spec mem c e4 e6 g4 g6 s q hinv dst128 (wire sa.val) rq.tos.val
                have hr6_le : r6.val ≤ most6.val := payloadWithinLinkCap hmost6_val hr6v
                have hhop6_some := hop6_for_some mem s.host { rq with destination := .V6 da, options := () }
                  dst128 _ hhop6_ok r6 hr6
                have hkey : sendKey (sendOf rq (List.replicate rq.payload.val 0)) =
                    ⟨true, wire sa.val, natBytes 16 dst128.val, rq.tos.val⟩ := by
                  simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                    RfcFormIpReading.ipAddrOf, ipWire_eq_wire, dst128, ← u128_from_be_bytes_wire]
                by_cases hbig : rq.payload > r6
                · have hgt : r6.val < rq.payload.val := hbig
                  have hhf : Host.header_for mem s.host rq = ok (.Never .TooLarge) := by
                    unfold Host.header_for
                    rw [hdst_eq]; dsimp only; simp only [lift, bind_ok]
                    rw [hhop6_some]
                    simp only [hbig, ↓reduceIte, bind_ok]
                  refine ⟨.Never .TooLarge, hhf, (fun _ h => by cases h), (fun h => by cases h), ?_⟩
                  intro f hf t; injection hf with hf; subst hf
                  have hfh_key : FirstHop (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths
                      (sendKey (sendOf rq (List.replicate rq.payload.val 0))) (natBytes 16 nh.val) := by
                    simpa [Whole.firstHop_cfg6, sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
                      RfcFormIpReading.ipAddrOf, ipWire_eq_wire, dst128, ← u128_from_be_bytes_wire] using hfh_nh
                  have hbuilt_disj :
                      ((∃ fr, Ipv6Built (hostOf c e4 e6 g4 g6) (sendOf rq (List.replicate rq.payload.val 0)) fr) ∧
                        ∀ fr, Ipv6Built (hostOf c e4 e6 g4 g6) (sendOf rq (List.replicate rq.payload.val 0)) fr →
                          min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
                            (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
                              (sendKey (sendOf rq (List.replicate rq.payload.val 0)))) < fr.bytes.length) ∨
                      ((sendOf rq (List.replicate rq.payload.val 0)).payload.length > 65535 ∧
                        ∃ fr, Ipv6Built (hostOf c e4 e6 g4 g6)
                          { sendOf rq (List.replicate rq.payload.val 0) with payload := [] } fr) := by
                    by_cases h65 : rq.payload.val ≤ 65535
                    · left
                      have hbuf_max : 40 + (List.replicate rq.payload.val (0 : UInt8)).length ≤ Usize.max := by
                        rw [List.length_replicate]
                        have h65u : (65575#usize : Usize).val ≤ Usize.max := by scalar_tac
                        change 65575 ≤ Usize.max at h65u
                        omega
                      let buf := mkBuf 40 (List.replicate rq.payload.val 0) hbuf_max
                      obtain ⟨_, _, _, _, _, _, _, _, hbuilt_buf⟩ :=
                        ipv6_built_of_write c e4 e6 g4 g6 rq sa da nh buf hsrc_eq hdst_eq
                          (by rw [mkBuf_length, List.length_replicate]; omega)
                          (by rw [mkBuf_length, List.length_replicate]; omega)
                          hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 (fun ⟨a, b⟩ => hdmc a b) hs1 hsmc hs_ok
                      have hdrop_buf : wire (buf.val.drop 40) = List.replicate rq.payload.val 0 := by
                        rw [wire_drop]; exact mkBuf_drop 40 _ _
                      rw [hdrop_buf] at hbuilt_buf
                      refine ⟨⟨_, hbuilt_buf⟩, ?_⟩
                      intro fr hbf
                      have hge := ipv6_built_bytes_ge _ _ _ hbf
                      have hplen : (sendOf rq (List.replicate rq.payload.val 0)).payload.length = rq.payload.val := by
                        change (List.replicate rq.payload.val (0 : UInt8)).length = rq.payload.val
                        exact List.length_replicate
                      rw [hplen] at hge
                      rw [hkey]
                      omega
                    · right
                      have hgt65 : (sendOf rq (List.replicate rq.payload.val 0)).payload.length > 65535 := by
                        change (List.replicate rq.payload.val (0 : UInt8)).length > 65535
                        rw [List.length_replicate]; omega
                      refine ⟨hgt65, ?_⟩
                      have hbuf_max : 40 + ([] : List UInt8).length ≤ Usize.max := by
                        have h40u : (40#usize : Usize).val ≤ Usize.max := by scalar_tac
                        change 40 ≤ Usize.max at h40u
                        simpa using h40u
                      let buf := mkBuf 40 [] hbuf_max
                      obtain ⟨_, _, _, _, _, _, _, _, hbuilt_buf⟩ :=
                        ipv6_built_of_write c e4 e6 g4 g6 rq sa da nh buf hsrc_eq hdst_eq
                          (by rw [mkBuf_length]; simp)
                          (by rw [mkBuf_length]; simp)
                          hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 (fun ⟨a, b⟩ => hdmc a b) hs1 hsmc hs_ok
                      have hdrop_buf : wire (buf.val.drop 40) = [] := by
                        rw [wire_drop]; exact mkBuf_drop 40 [] hbuf_max
                      rw [hdrop_buf] at hbuilt_buf
                      exact ⟨_, hbuilt_buf⟩
                  refine ⟨.send6 t (sendOf rq (List.replicate rq.payload.val 0)) [] (.refused .tooLarge),
                    ⟨hv6_send, (by intro h; cases h),
                      Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, hbuilt_disj, ⟨natBytes 16 nh.val, hfh_key⟩⟩))⟩,
                      (fun _ _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), (fun _ _ _ hf => by cases hf),
                      q.paths, q.sent6Frag, Or.inl ⟨rfl, rfl, rfl⟩, by cases q; simp⟩,
                    rfl, rfl, rfl, rfl, rfl⟩
                · have hbig' : ¬ rq.payload > most6 := by
                    have : ¬ r6.val < rq.payload.val := hbig
                    intro h
                    have : most6.val < rq.payload.val := h
                    omega
                  have hstep1 : Host.header_for mem s.host rq =
                      ((if rq.payload > most6 then ok (.Never .TooLarge)
                       else do
                         let i1 ← fictionet_interface_datagrams.length v6.HEADER
                         let i2 ← i1 + rq.payload
                         ok (.Now ⟨v6.HEADER, ⟨.V6 (core.num.U128.to_be_bytes nh), i2, rq.tos⟩, 0#usize⟩)) :
                        Result (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
                          fictionet_interface_datagrams.SendRefusal)) := by
                    unfold Host.header_for
                    rw [hdst_eq]; dsimp only; simp only [lift, bind_ok]
                    rw [hhop6_some]
                    simp only [hbig, ↓reduceIte, bind_ok]
                    cases hp : s.host.payload_max with
                    | mk m4 m6 => simp only [most6, hp]; rfl
                  have hfit : rq.payload.val + 40 ≤
                      min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
                        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
                        ⟨true, wire sa.val, natBytes 16 dst128.val, rq.tos.val⟩) := by
                    have : ¬ r6.val < rq.payload.val := hbig
                    omega
                  exact header_spec_v6_now mem c e4 e6 g4 g6 s q rq sa da nh paths' hinv
                    hsrc_eq hdst_eq hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 hdmc hs1 hsmc hs_ok
                    hfh_nh hcache' hpaths' hstep1 hbig' hfit

/-- Master **unconditional** specification for `Ip.header`, `Ip.want`, and `Ip.wrap`
(zero `SendOk` hypotheses, zero `hmono`/`hfresh`, universal MTU, unconditional
`127/8` refusal, protocol 46 RSVP refusal, `> 65535` `TooLarge`, and `Sending.Later`
waking via `want_wake`). -/
theorem header_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    HeaderSpecProp mem c e4 e6 g4 g6 s q rq := by
  cases hdst_eq : rq.destination with
  | V4 da => exact header_spec_v4 mem c e4 e6 g4 g6 s q rq da hinv hdst_eq
  | V6 da => exact header_spec_v6 mem c e4 e6 g4 g6 s q rq da hinv hdst_eq

/-- An IPv4 packet wrapped into a buffer admitted by the path MTU is atomic. -/
theorem wrap_ipv4_atomic {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (now : U64)
    (src dst : Std.Array U8 4#usize) (out sent : Slice U8)
    (source : rq.source = .V4 src) (destination : rq.destination = .V4 dst)
    (room : 20 ≤ out.length) (packetSize : out.length ≤ 65535)
    (pathMtu : Nat) (fits : out.length ≤ pathMtu)
    (notHeld : ∀ t : U64, t.val = max (min now.val (U64.max - 1)) s.host.now.val →
      Host.dont_fragment4 mem { s.host with now := t } (core.num.U32.from_be_bytes dst) = ok true)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
      mem s now rq out = ok (s', sent)) :
    ∃ d, Ipv4Encodes d (wire sent.val) ∧ Ipv4Atomic d ∧
      d.header.identification.toNat = 0 ∧ d.header.totalLength.toNat ≤ pathMtu := by
  -- NOT PROVED (yet): `wrap` now runs `Host::dont_fragment4` after `cache_hop4`; `notHeld` gives
  -- Don't Fragment at the call's clock, but the proof that `cache_hop4` keeps the path MTU arena,
  -- its count, the learned flag and the clock is not done.
  -- RULING calls.md #5 (2026-12-03): Linux. Non-atomic sends not rate-limited; native change: keyed per-destination Identification counters (failing-first test, regen); profile clause replaces Ipv4IdentificationUnique for non-atomic sends; the notHeld premise on wrap_ipv4_atomic / ipv4_send_current_path_rfc comes out.
  sorry

/-- A routed IPv4 send uses the ceiling exposed to the transport. Accepted
packets are atomic and an oversized request returns its size error. -/
theorem ipv4_send_current_path_rfc {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (now : U64)
    (src dst : Std.Array U8 4#usize) (sizes : U32 × U32)
    (source : rq.source = .V4 src) (destination : rq.destination = .V4 dst)
    (minLink : 576 ≤ s.host.config.mtu.val) (maxLink : s.host.config.mtu.val ≤ 65535)
    (linkPayload : s.host.payload_max.1.val = s.host.config.mtu.val - 20)
    (query : Ip.max_sizes4 mem s now
      (core.num.U32.from_be_bytes src, core.num.U32.from_be_bytes dst, rq.tos) = ok sizes)
    (probe : U32) (hprobe : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (route : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      mem s { rq with payload := probe } = ok (.Now hprobe))
    (notHeld : ∀ t : U64, t.val = max (min now.val (U64.max - 1)) s.host.now.val →
      Host.dont_fragment4 mem { s.host with now := t } (core.num.U32.from_be_bytes dst) = ok true) :
    (rq.payload.val > sizes.2.val →
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header mem s rq =
        ok (.Never .TooLarge)) ∧
    (∀ hd, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
        mem s rq = ok (.Now hd) →
      ∀ (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (out sent : Slice U8),
        out.length = 20 + rq.payload.val →
        Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
          mem s now rq out = ok (s', sent) →
        ∃ d, Ipv4Encodes d (List.map (fun b : U8 => UInt8.ofBitVec b.bv) sent.val) ∧
          Ipv4Atomic d ∧ d.header.identification.toNat = 0 ∧
          d.header.totalLength.toNat ≤ sizes.2.val + 20 ∧
          ∀ frags, ¬ Ipv4Fragmentation (sizes.2.val + 20) d frags) := by
  -- NOT PROVED (yet): rests on `header_ipv4_path_oversize` and `wrap_ipv4_atomic`, and
  -- `Host::payload_max4` now reads the IPv4 path MTU arena, whose success this statement does not assume.
  -- RULING calls.md #3 (2026-12-03): keep native PMTU expiry (Linux = RFC 1191 6.3 / RFC 8201 5.3). Expiry is the spec's increase step; IpInv must let path-MTU records expire across clock moves; config premise path_mtu_expiry_ms >= 300000; spec stamps tooBigAt only on a decrease (witness run first).
  sorry

/-- `Ip.want` always succeeds and preserves `IpInv` (only possibly setting `want_wake := 0`). -/
theorem want_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State) (now : U64)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    ∃ s',
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want mem s now rq = ok s' ∧
      s'.host.now = s.host.now ∧
      s'.host.icmp.count = s.host.icmp.count ∧
      s'.reasm = s.reasm ∧
      IpInv mem c e4 e6 g4 g6 s' q := by
  obtain ⟨o, ho, _⟩ := header_spec mem c e4 e6 g4 g6 s q rq hinv
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
  have hhf : Host.header_for mem s.host rq = ok o := ho
  rw [ip_call_time_eq, bind_ok, hhf, bind_ok]
  cases o with
  | Now _ => exact ⟨s, by simp, rfl, rfl, rfl, hinv⟩
  | Never _ => exact ⟨s, by simp, rfl, rfl, rfl, hinv⟩
  | Later =>
    have hinv_ww : ∀ (ww : U64), IpInv mem c e4 e6 g4 g6 { s with host := { s.host with want_wake := ww } } q :=
      fun _ => { hinv with frozen := hinv.frozen_of rfl rfl rfl rfl rfl }
    simp only [bind_ok, ↓reduceIte]
    let eff : U64 := if ipCallNow now > s.host.now then ipCallNow now else s.host.now
    have heff_ok : (if ipCallNow now > s.host.now then ok (ipCallNow now) else ok s.host.now) = ok eff := by
      dsimp only [eff]; split_ifs <;> rfl
    rw [heff_ok, bind_ok]
    obtain ⟨i, hi, hiv⟩ := ok_of_spec
      (U64.sub_spec (x := core.num.U64.MAX) (y := 1000#u64) (by decide))
    rw [millis_eq, hi, bind_ok]
    by_cases hlt : eff < i
    · simp only [hlt, ↓reduceIte]
      have hmax64 : core.num.U64.MAX.val = U64.max := by
        simp only [core.num.U64.MAX, U64.max, U64.numBits]; rfl
      have hi_val : i.val = U64.max - 1000 := by
        have h1000 : (1000#u64 : U64).val = 1000 := rfl
        rw [hiv.1, hmax64, h1000]
      obtain ⟨i1, hi1, _⟩ := ok_of_spec
        (U64.add_spec (x := eff) (y := 1000#u64) (by
          have hltv : eff.val < i.val := hlt
          have h1000 : (1000#u64 : U64).val = 1000 := rfl
          have hmax_ge : 1000 ≤ U64.max := by simp [U64.max, U64.numBits]
          omega))
      exact ⟨{ s with host := { s.host with want_wake := i1 } }, by rw [hi1, bind_ok], rfl, rfl, rfl, hinv_ww i1⟩
    · simp only [hlt, ↓reduceIte]
      exact ⟨{ s with host := { s.host with want_wake := 0#u64 } }, rfl, rfl, rfl, rfl, hinv_ww 0#u64⟩

end IpLayerSend
