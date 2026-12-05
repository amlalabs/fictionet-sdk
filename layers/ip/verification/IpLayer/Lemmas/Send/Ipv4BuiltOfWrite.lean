import IpLayer.Lemmas.Queue.SlotPush
import IpLayer.Lemmas.Reassemble.Drain
import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.SpecFields.StepSend
import IpLayer.Lemmas.SpecFields.HostState
import IpLayer.Lemmas.SpecFields.MaySend
import IpLayer.Lemmas.SpecFields.Whole

/-! # IP send, prepare, emit, unsent, pull, want, wake, max_sizes4, and recoverability

This file: `sendOf`, `ipWire_eq_wire`, `OwedFrameOk`, `IpInv0`, `recOn`, `frozen_of`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerSend

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}

/-! ## Request reading and core invariants -/

/-- A translated `IpSend` with its payload octets, read as `rfc/ip`'s `Send`.
Definitionally equal to `RfcFormIpReading.ipSendOf`. -/
abbrev sendOf := RfcFormIpReading.ipSendOf

theorem ipWire_eq_wire (l : List U8) : RfcFormIpReading.ipWire l = wire l := rfl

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

/-- The host's payload limits and its IPv6 link MTU: the IPv4 payload limit is the link MTU less
the 20-octet header; the IPv6 one is the records' IPv6 MTU less the 40-octet header, at most
65,535; that MTU is the host's, between `min mtu 1280` and the link MTU. -/
structure PayloadMax (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) : Prop where
  payload4 : s.host.payload_max.1.val = c.mtu.val - 20
  payload6 : s.host.payload_max.2.val = min ((q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 - 40) 65535
  mtu6_eq : (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 = IpLayerPmtu.hostMtu6 s.host
  mtu6_floor : min c.mtu.val 1280 ≤ (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
  mtu6_le : (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 ≤ c.mtu.val

/-- `PayloadMax` reads the host only through its payload limits and its IPv6 link MTU, and the
records only through their IPv6 MTU: a step that keeps those keeps it. -/
theorem PayloadMax.frame {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
    {g6 : List U128} {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q q' : Whole.State}
    (h : PayloadMax c e4 e6 g4 g6 s q)
    (payload : s'.host.payload_max = s.host.payload_max)
    (hostMtu6 : IpLayerPmtu.hostMtu6 s'.host = IpLayerPmtu.hostMtu6 s.host)
    (mtu6 : (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 = (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6) :
    PayloadMax c e4 e6 g4 g6 s' q' :=
  { payload4 := by rw [payload]; exact h.payload4
    payload6 := by rw [payload, mtu6]; exact h.payload6
    mtu6_eq := by rw [hostMtu6, mtu6]; exact h.mtu6_eq
    mtu6_floor := by rw [mtu6]; exact h.mtu6_floor
    mtu6_le := by rw [mtu6]; exact h.mtu6_le }

/-- Core invariant linking an `Ip` state `s` to `RfcFormIpHost.Whole.State` `q`
on memory `mem` and host configuration `(c, e4, e6, g4, g6)`. -/
structure IpInv0
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) : Prop where
  memLaws : MemLaws mem
  cfgEq : s.host.config = c
  cfgOk : ConfigOk c e4 e6 g4 g6
  pmax : PayloadMax c e4 e6 g4 g6 s q
  addr4 : ∃ s4, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref s.host.v4 = ok s4 ∧
    s.host.v4_len.val ≤ s4.length ∧ s4.val.take s.host.v4_len.val = e4
  addr6 : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6 = ok s6 ∧
    s.host.v6_len.val ≤ s6.length ∧ s6.val.take s.host.v6_len.val = e6
  groups4 : s.host.groups4_len.val ≤ 8 ∧
    s.host.groups4.val.take s.host.groups4_len.val = g4
  groups6 : s.host.groups6_len.val ≤ 8 ∧
    s.host.groups6.val.take s.host.groups6_len.val = g6
  last4 : ∀ d nh, s.host.last4 = (d, some nh) →
    s.host.redirect4_set = false ∧
    ∀ src tos, src.val / 2 ^ 24 ≠ 0 → e4.any (fun e => decide (e.address = src)) = true →
      hop4For c e4 none src d tos = some nh
  last4Redir : s.host.redirect4_set = true → s.host.last4 = (0#u32, none)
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
  /-- The ICMP limiter's last time is no later than the host clock, and the host clock is below `u64::MAX`:
  every call reads its time through `call_time`. -/
  limitNow : s.host.limit.last.val ≤ s.host.now.val ∧ s.host.now.val < U64.max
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
  pmtu : q.paths.paths = IpLayerPmtu.pmtuPaths s.host.pmtu6.val ∧
    IpLayerPmtu.TableOk c.mtu.val s.host.pmtu6.val
  /-- The IPv4 transport query sees the current tagged cache and its MTU floor. -/
  pmtu4 : q.pmtu4 = IpLayerPmtu.ipv4CacheOf s.host.pmtu4 ∧
    ∀ row ∈ s.host.pmtu4.val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val
  /-- The native and formal hosts admit acquisition datagrams in the same mode. -/
  acquiring4 : q.acquiring4 = (match s.host.acquiring4 with | .No => false | .OnLink => true)

/-- `IpInv0` and no slot of the reassembly table is held (the held slot of an arrival that completed a datagram
is the one case where `IpInv0` holds and this does not). -/
structure IpInv
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) : Prop
    extends IpInv0 mem c e4 e6 g4 g6 s q where
  holdNone : s.reasm.holding = s.reasm.count

/-- The frozen facts survive a step that changes neither the counts nor the data room. -/
theorem IpInv0.frozen_of
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q q' : Whole.State}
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

theorem sendLimit_cfg6_v4 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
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

theorem payloadWithinLinkCap {p cap link path : Nat}
    (hcap : cap = min (link - 40) 65535) (payload : p + 40 = min 65575 (min link path)) :
    p ≤ cap := by omega

/-- `Host.payload_max6` under `IpInv`: the least of the link MTU and the
estimate of any IPv6 path to `d`, less the 40-octet header (RFC 8201 5.4). -/
theorem payload_max6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (d : U128) (src : List UInt8) (tos : Nat) :
    ∃ r : U32, Host.payload_max6 mem s.host d = ok r ∧
      r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) := by
  obtain ⟨hlo, _⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  obtain ⟨r, hr, hrv⟩ := IpLayerPmtu.path_payload6_spec s.host.pmtu6 s.host.payload_max.2 d
  refine ⟨r, by unfold Host.payload_max6; exact hr, ?_⟩
  have ht : s.host.pmtu6.val.length = 61 := by simp
  rw [sendLimit6_entry q ht hinv.pmtu.1 rfl]
  have hslot : IpLayerPmtu.slotOf (natBytes 16 d.val) = d.val % 61 :=
    IpLayerPmtu.slotOf_natBytes d.val (by have := d.hmax; simpa using this)
  simp only [hslot]
  have hm2 := hinv.pmax.payload6
  have floor := hinv.pmax.mtu6_floor
  by_cases h0 : (IpLayerPmtu.slot s.host.pmtu6.val (d.val % 61)).mtu.val = 0
  · simp only [h0, ↓reduceIte] at hrv ⊢
    omega
  · simp only [h0, ↓reduceIte] at hrv ⊢
    obtain ⟨lo, hi⟩ := hinv.pmtu.2 _ (IpLayerPmtu.slot_mem (by rw [ht]; exact Nat.mod_lt _ (by decide))) h0
    omega

/-- `Host.hop6_for` passes on what `Host.route6_for` refuses. -/
theorem hop6_for_err
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (h : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (d : U128)
    (e : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal)
    (hr : Host.route6_for mem h rq d = ok (.Err e)) : Host.hop6_for mem h rq d = ok (.Err e) := by
  unfold Host.hop6_for; rw [hr, bind_ok]

/-- `Host.hop6_for` with no next hop. -/
theorem hop6_for_none
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (h : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (d : U128)
    (hr : Host.route6_for mem h rq d = ok (.Ok none)) : Host.hop6_for mem h rq d = ok (.Ok none) := by
  unfold Host.hop6_for; rw [hr, bind_ok]
  simp [core.option.Option.is_some]

/-- `Host.hop6_for` with a next hop: never a payload longer than the path allows. -/
theorem hop6_for_some
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (h : Host M A4 A6 R4 R6 Sl Re Ms Mb)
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
    refine ⟨st', CacheAfterSendFields.spec
        { failed_eq := rfl, positive_eq := rfl, paths_eq := rfl, routes_from := (fun _ h => nomatch h),
          route_cached := (fun h => by rw [hdt] at h; exact Bool.noConfusion h) },
      ⟨hf, hpa, (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩⟩
  · have hdf_b : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false :=
      Bool.eq_false_iff.mpr hdir
    simp only [hdf_b, Bool.false_eq_true, ↓reduceIte, hne] at hhop
    by_cases hg : c.gateway4 = 0#u32
    · simp [hg] at hhop
    · simp only [hg, ↓reduceIte, Option.some.injEq] at hhop
      subst hhop
      let st' : HostPaths := { st with routes := [⟨k, natBytes 4 c.gateway4.val⟩] }
      refine ⟨st', CacheAfterSendFields.spec
          { failed_eq := rfl, positive_eq := rfl, paths_eq := rfl,
            routes_from := (fun e he => by
          simp only [st', List.mem_singleton] at he; exact Or.inr he),
            route_cached := (fun _ => by simp [st', HostPaths.route, k]) },
        ⟨hf, hpa, fun e he => by
          simp only [st', List.mem_singleton] at he; subst he
          exact ⟨fun h => by simp [k] at h, fun _ => Or.inr ⟨hg, rfl⟩⟩,
          fun _ _ _ _ h => nomatch h⟩⟩

/-! ## Universal recoverability and finished states -/

/-- The run `l` extended by `ext`, the host's own events at `t` or later, ends in `q'` with nothing owed,
reassembled or held. -/
private structure DrainedOwed (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (t : Nat) (l ext : List Whole.Ev) (q' : Whole.State) : Prop where
  runs : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) (l ++ ext) q'
  on_time : Whole.OnTimeLog (hostOf c e4 e6 g4 g6) ipChoices
    (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time (l ++ ext)
  own : ∀ e ∈ ext, (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).Own e
  time_ge : ∀ e ∈ ext, ∀ t', (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some t' → t ≤ t'
  owed_nil : q'.owed = []
  reasm_nil : q'.reasm = []
  held_none : q'.held = none

/-- Sending the first owed frame `f` (the rest `rest`) at `t`: a step to `q1` by `.out` or `.outTooBig` that
keeps the drained state's invariants. -/
private structure OwedStep (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (redir : Option (U32 × U32 × U8 × U32)) (t : Nat) (f : StackBoundary.Frame)
    (rest : List StackBoundary.Frame) (q : Whole.State) (ev : Whole.Ev) (q1 : Whole.State) : Prop where
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev q1
  event_eq : ev = .out t f ∨ ev = .outTooBig t f
  owed_eq : q1.owed = rest
  reasm_nil : q1.reasm = []
  held_none : q1.held = none
  paths_inv : PathsInv c redir q1.paths
  sent4_atomic : ∀ p ∈ q1.sent4, Ipv4Atomic p.2

private theorem drain_owed (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) :
    ∀ (fs : List StackBoundary.Frame) (t : Nat) (l : List Whole.Ev) (q : Whole.State),
      Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q →
      Whole.OnTimeLog (hostOf c e4 e6 g4 g6) ipChoices
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time l →
      q.owed = fs → q.reasm = [] → q.held = none → PathsInv c redir q.paths →
      (∀ p ∈ q.sent4, Ipv4Atomic p.2) →
      (∀ f ∈ fs, OwedFrameOk c e4 e6 g4 g6 redir f) →
      ∃ ext q', DrainedOwed c e4 e6 g4 g6 t l ext q' := by
  intro fs
  induction fs with
  | nil =>
    intro t l q hrun hlog hnil hreasm hheld _ _ _
    exact ⟨[], q,
      { runs := by simpa using hrun, on_time := by simpa using hlog, own := (fun _ h => by cases h),
        time_ge := (fun _ h => by cases h), owed_nil := hnil, reasm_nil := hreasm, held_none := hheld }⟩
  | cons f rest ih =>
    intro t l q hrun hlog hcons hreasm hheld hpaths hat hokfs
    obtain ⟨hflen, _, hfv4, hfhop⟩ := hokfs f List.mem_cons_self
    obtain ⟨hfh, paths', hcache, hpaths'⟩ := hfhop q.paths hpaths
    have hstep_ex : ∃ ev q1, OwedStep c e4 e6 g4 g6 redir t f rest q ev q1 := by
      by_cases his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true
      · by_cases hfit : f.bytes.length ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes))
        · let q1 : Whole.State :=
            { q with owed := rest, paths := paths',
                     sent6 := q.sent6 ++ [(source6 f.bytes, destination6 f.bytes)] }
          refine ⟨.out t f, q1,
              { step := Whole.StepOutFacts.step (rest := rest) (paths := paths')
                  { owed_head := hcons, fits_link := ?_, fits_path := ?_, first_hop := hfh, cache := hcache,
                    next_state := (by simp [his6, q1]) },
                event_eq := Or.inl rfl, owed_eq := rfl, reasm_nil := hreasm, held_none := hheld,
                paths_inv := hpaths', sent4_atomic := hat }⟩
          · simpa only [his6, ↓reduceIte] using Nat.le_trans hfit (Nat.min_le_left _ _)
          · simpa only [his6, ↓reduceIte] using Nat.le_trans hfit (Nat.min_le_right _ _)
        · -- RFC 8201 4: the frame outgrew its path; it is dropped.
          refine ⟨.outTooBig t f, { q with owed := rest },
              { step := Whole.StepOutTooBigFacts.step (rest := rest)
                  { owed_head := hcons, is_ipv6 := his6, too_big := (by omega), state_eq := rfl },
                event_eq := Or.inr rfl, owed_eq := rfl, reasm_nil := hreasm, held_none := hheld,
                paths_inv := hpaths, sent4_atomic := hat }⟩
      · have his6_f : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false :=
          Bool.eq_false_iff.mpr his6
        have hflen4 : f.bytes.length ≤ c.mtu.val := hflen
        obtain ⟨dg, hdg, hdf, hmf, hfo⟩ := (hfv4 his6_f).1
        have hdg_at : Ipv4Atomic dg := ⟨hdf, hmf, hfo⟩
        have huniq1 : Ipv4IdentificationUnique (hostOf c e4 e6 g4 g6).mdl (q.sent4 ++ [(t, dg)]) :=
          id_unique_append_atomic _ t (hostOf_mdl_pos c e4 e6 g4 g6) q.sent4 dg hat hdg_at
        let q1 : Whole.State := { q with owed := rest, paths := paths', sent4 := q.sent4 ++ [(t, dg)] }
        refine ⟨.out t f, q1,
            { step := Whole.StepOutFacts.step (rest := rest) (paths := paths')
                { owed_head := hcons, fits_link := ?_, fits_path := ?_, first_hop := hfh, cache := hcache,
                  next_state := ?_ },
              event_eq := Or.inl rfl, owed_eq := rfl, reasm_nil := hreasm, held_none := hheld,
              paths_inv := hpaths', sent4_atomic := ?_ }⟩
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
    obtain ⟨ev, q1, hos⟩ := hstep_ex
    have hstep := hos.step
    have hev := hos.event_eq
    have ho1 := hos.owed_eq
    have hr1 := hos.reasm_nil
    have hh1 := hos.held_none
    have hp1 := hos.paths_inv
    have hat1 := hos.sent4_atomic
    have hrun1 : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
        (l ++ [ev]) q1 := Machines.Rfc.Runs.snoc hrun hstep
    have hlog1 : Whole.OnTimeLog (hostOf c e4 e6 g4 g6) ipChoices
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time (l ++ [ev]) :=
      IpLayerRuns.onTimeLog_snoc hlog hrun (fun _ _ ⟨k, r, hm, _⟩ => by
        rw [hreasm] at hm; cases hm)
    obtain ⟨ext, q', hd⟩ :=
      ih t (l ++ [ev]) q1 hrun1 hlog1 ho1 hr1 hh1 hp1 hat1
        (fun x hx => hokfs x (List.mem_cons_of_mem _ hx))
    refine ⟨ev :: ext, q',
      { runs := by simpa [List.append_assoc] using hd.runs
        on_time := by simpa [List.append_assoc] using hd.on_time
        own := ?_, time_ge := ?_
        owed_nil := hd.owed_nil, reasm_nil := hd.reasm_nil, held_none := hd.held_none }⟩
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | hm
      · rcases hev with rfl | rfl <;> exact ⟨rfl, rfl⟩
      · exact hd.own e hm
    · intro e he t' ht'
      simp only [List.mem_cons] at he
      rcases he with rfl | hm
      · rcases hev with rfl | rfl <;>
        · simp only [Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'
          subst ht'; exact le_refl t
      · exact hd.time_ge e hm t' ht'

/-- `Whole.OnTimeLog` of the IP host spec's own time function. -/
abbrev LogOnTime (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (l : List Whole.Ev) : Prop :=
  Whole.OnTimeLog (hostOf c e4 e6 g4 g6) ipChoices (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time l

/-- In a related state no slot is finished (the finished slot of a run is the held one, and none is held). -/
theorem IpInv0.unfinished
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {l : List Whole.Ev} {q : Whole.State}
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hinv : IpInv0 mem c e4 e6 g4 g6 s q) :
    ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z := by
  intro e he ⟨n, z, hf⟩
  have := (IpLayerRuns.specInv_of_runs hrun).2 e.1 e.2 n z he hf
  rw [hinv.heldNone] at this
  simp at this

theorem IpInv.unfinished
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {l : List Whole.Ev} {q : Whole.State}
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z :=
  IpInv0.unfinished hrun hinv.toIpInv0

/-- **A related state whose reassemblies are not past their deadline at `t` can still be finished from
`t`**: expire the slots earliest deadline first, each at its own deadline (all are at `t` or later),
then send what is owed. -/
theorem recoverable_of_not_overdue
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (l : List Whole.Ev) (q : Whole.State)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) l q)
    (hinv : IpInv0 mem c e4 e6 g4 g6 s q) (hlog : LogOnTime c e4 e6 g4 g6 l) (t : Nat)
    (hno : ¬ q.Overdue (hostOf c e4 e6 g4 g6) t) :
    (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).Recoverable l t := by
  have hunf := hinv.unfinished hrun
  have hdl : ∀ e ∈ q.reasm, t ≤ e.2.first + timeout (hostOf c e4 e6 g4 g6) e.1 := by
    intro e he
    by_contra hlt
    exact hno (Whole.State.OverdueFields.spec (k := e.1) (r := e.2)
      { mem := he, unfinished := hunf e he, past_deadline := by omega })
  obtain ⟨D⟩ :=
    reasm_drain_recoverable_with_owe (hostOf c e4 e6 g4 g6) ipChoices
      (OwedFrameOk c e4 e6 g4 g6 (redirOf s.host)) l q t hinv.heldNone hrun hlog hunf hdl
      (fun k r hm hk => hinv.reasmV4Ok k r hm hk (redirOf s.host) q.paths hinv.paths)
  have hdrain_post := D.post
  have ht_le := hdrain_post.t_le
  have hrun1 := hdrain_post.runs
  have hlog1 := hdrain_post.on_time
  have hio1 := hdrain_post.ext_quiet
  have hadded_ok := hdrain_post.added_ok
  have hreasm1 := hdrain_post.reasm_empty
  have howed1 := hdrain_post.owed_eq
  have hpaths1 := hdrain_post.paths_eq
  have hs4_1 := hdrain_post.sent4_eq
  have hheld1 := hdrain_post.held_none
  have hok_all : ∀ f ∈ D.q'.owed, OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f := by
    intro f hf
    rw [howed1, List.mem_append] at hf
    rcases hf with h1 | h2
    · exact hinv.owedOk f h1
    · exact hadded_ok f h2
  obtain ⟨ext2, q2, hd2⟩ :=
    drain_owed c e4 e6 g4 g6 (redirOf s.host) D.q'.owed D.T (l ++ D.ext) D.q' hrun1 hlog1 rfl hreasm1 hheld1
      (by rw [hpaths1]; exact hinv.paths) (by rw [hs4_1]; exact hinv.sent4Atomic) hok_all
  refine ⟨D.ext ++ ext2, ?_, ?_, Whole.WholeFinished.finished (q := q2)
    { runs := by simpa [List.append_assoc] using hd2.runs, owed_nil := hd2.owed_nil,
      reasm_nil := hd2.reasm_nil, held_none := hd2.held_none,
      on_time := by rw [← List.append_assoc]; exact hd2.on_time }⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact ⟨(hio1 e h1).below_nil, (hio1 e h1).above_nil⟩
    · exact hd2.own e h2
  · intro e he t0 ht0
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨te, htm, hle, _⟩ := (hio1 e h1).timed
      rw [htm, Option.some.injEq] at ht0
      omega
    · exact Nat.le_trans ht_le (hd2.time_ge e h2 t0 ht0)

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
  obtain ⟨ext, _, hfrom, hfin⟩ := hrec
  obtain ⟨qf, hfin⟩ := Whole.whole_finished_fields hfin
  have hrunf := hfin.runs
  have hreasmf := hfin.reasm_nil
  have hlogf := hfin.on_time
  refine ⟨IpLayerRuns.onTimeLog_prefix hlogf, ?_⟩
  intro hov
  obtain ⟨k, r, hov⟩ := hov.fields
  have hm := hov.mem
  have hun := hov.unfinished
  have hlate := hov.past_deadline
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

/-- The `OnTime` obligation of a call whose events `es` are at `c` or untimed, from the state `(l, q0)`, whose
unfinished reassemblies are sound, to the related state `(l ++ es, q)`. -/
theorem onTime_of_runs_sound
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (l es : List Whole.Ev) (q0 q : Whole.State)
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

/-! ## Building IPv4 & IPv6 packets for `Ipv4Built`, `Ipv6Built`, and `SendResultUp` -/

/-- Construct a valid `Slice U8` of `n` zero bytes plus `pay` (when `n + pay.length ≤ Usize.max`). -/
def mkBuf (n : Nat) (pay : List UInt8) (h : n + pay.length ≤ Usize.max) : Slice U8 :=
  let l : List U8 := List.replicate n 0#u8 ++ pay.map (fun b => UScalar.mk (ty := .U8) b.toBitVec)
  Slice.from l (by simp only [l, List.length_append, List.length_replicate, List.length_map]; exact h)

theorem mkBuf_length (n : Nat) (pay : List UInt8) (h : n + pay.length ≤ Usize.max) :
    (mkBuf n pay h).length = n + pay.length := by
  simp [mkBuf, Slice.length]

theorem mkBuf_drop (n : Nat) (pay : List UInt8) (h : n + pay.length ≤ Usize.max) :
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
theorem init6_payload (rq : fictionet_interface_datagrams.IpSend U32 Unit) (p p' : List UInt8) :
    Initialization6Send (sendOf rq p) = Initialization6Send (sendOf rq p') := rfl

/-- The native IPv6 initialization test (`initialization6`) answers the spec's
`Initialization6Send` for the same request: an initializing ICMPv6 datagram with Hop Limit
255 to a solicited-node group or to all-routers. -/
theorem initialization6_eq (rq r : fictionet_interface_datagrams.IpSend U32 Unit)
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

/-- `ipv4.write` of the request's header into `out` gives `out'`, whose first 20 octets encode the atomic
IPv4 datagram `dg` the spec builds from the request and the payload after them. -/
structure Ipv4BuiltOfWrite (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (s d : Std.Array U8 4#usize)
    (out : Slice U8) (clockMs : Nat) (out' : Slice U8) (dg : Ipv4Datagram) : Prop where
  write_eq : fictionet_proto_ip.ipv4.write out
      { tos := rq.tos, identification := 0#u16, dont_fragment := true,
        ttl := rq.hop_limit.getD c.hop_limit, protocol := rq.protocol,
        source := core.num.U32.from_be_bytes s, destination := core.num.U32.from_be_bytes d } =
      ok (true, out')
  length_eq : out'.length = out.length
  drop_eq : out'.val.drop 20 = out.val.drop 20
  encodes : Ipv4Encodes dg (wire out'.val)
  total_length : dg.header.totalLength.toNat = out.length
  tos_eq : dg.header.tos.toNat = rq.tos.val
  atomic : Ipv4Atomic dg
  built : Ipv4Built (hostOf c e4 e6 g4 g6) clockMs (sendOf rq (wire (out.val.drop 20))) dg

/-- When `ipv4.write` succeeds on `out` with `DF=1, ID=0` and the parameters of `rq`,
the resulting atomic datagram satisfies `Ipv4Built`. -/
theorem ipv4_built_of_write (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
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
    ∃ out' dg, Ipv4BuiltOfWrite c e4 e6 g4 g6 rq s d out clockMs out' dg := by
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
  have he4_ok := hok.addrs4_ok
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
    refine Ipv4HostMaySendFields.spec
        { ttl_ne := (by omega), source_ok := ?_, dest_not_this_network := ?_, loopback_off_network := ?_,
          link_broadcast_ok := (fun h => Bool.noConfusion h) }
    · rcases hsrc_ok with ⟨_, hinit, hudp, hs0, hdmax⟩ | ⟨hsnz, hheld⟩
      · right
        refine ⟨hinit, by rw [hsrc_n]; exact hs0, ?_, by rw [hproto]; exact hudp⟩
        unfold v4IsLimitedBroadcast
        rw [hdst_n, hdmax]; rfl
      · left
        have hheld' : ∃ e ∈ e4, e.address = src32 := by
          simpa [List.any_eq_true, beq_iff_eq] using hheld
        obtain ⟨e, he, haddr⟩ := hheld'
        have he4 := he4_ok e he
        have he0 := he4.net_ne_zero; have he127 := he4.net_ne_loopback
        have he224 := he4.net_below_multicast; have henb := he4.not_directed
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
          have h127 := (he4_ok e he).net_ne_loopback
          rw [haddr] at h127; omega
      · unfold v4IsLoopback; rw [hdst_n]; omega
  obtain ⟨time, horig⟩ := originatedOptions_nil (addr4 (wire s.val)) clockMs
  have hbuilt : Ipv4Built (hostOf c e4 e6 g4 g6) clockMs (sendOf rq (wire (out.val.drop 20))) dg := by
    have hs_len : (wire s.val).length = 4 := by rw [wire_length]; exact s.property
    have hd_len : (wire d.val).length = 4 := by rw [wire_length]; exact d.property
    refine Ipv4BuiltFields.spec
        { ipv4 := (by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq]),
          source_len := (by simp [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf]; exact hs_len),
          destination_len := (by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf]; exact hd_len),
          src_eq := (by simp [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf]; exact hdg_src),
          dst_eq := (by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf]; exact hdg_dst),
          protocol_eq := (by simp [sendOf, RfcFormIpReading.ipSendOf, hproto]),
          tos_eq := (by simp [sendOf, RfcFormIpReading.ipSendOf, htos]),
          ttl_eq := (by simp [sendOf, RfcFormIpReading.ipSendOf, httl', httl_eq]),
          df_honored := (fun _ => hdf), mf_clear := hmf, offset_zero := hfo,
          payload_eq := (by simp [sendOf, RfcFormIpReading.ipSendOf, hpay, wire_eq]),
          options := ⟨[], time, requestOptions4_nil,
        by simp [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf, hopts]; exact horig⟩,
          encodes := ⟨wire out'.val, henc⟩,
          may_send := (by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq]; exact hmay) }
  exact ⟨out', dg,
    { write_eq := hw, length_eq := hlen', drop_eq := hdrop_u8, encodes := henc, total_length := htot,
      tos_eq := htos, atomic := ⟨hdf, hmf, hfo⟩, built := hbuilt }⟩

end IpLayerSend
