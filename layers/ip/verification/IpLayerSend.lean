import IpLayerQueue
import LayerRfc

/-! # IP send, prepare, emit, unsent, pull, want, wake, and recoverability

Defines `IpInv` (linking `Ip` with `reasm.count = 0` to `RfcFormIpHost.Whole.State`),
proves that every `IpInv` state is always `Recoverable` (by draining `q.owed` via
`.out` steps) and `Finished` when `q.owed = []`, and proves `pull`, `want`, `wake`,
`prepare`, `emit`, `unsent`, `header`, and `wrap` against
`FictionetSpec.Ip.Host.Whole.Step`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerSend

/-! ## Request reading and core invariants -/

/-- A translated `IpSend` with its payload octets, read as `rfc/ip`'s `Send`. -/
def sendOf (rq : fictionet_interface_datagrams.IpSend U32 Unit) (pay : List UInt8) :
    FictionetSpec.Ip.Host.Send where
  ipv6 := match rq.destination with | .V6 _ => true | .V4 _ => false
  source := addrOf rq.source
  destination := addrOf rq.destination
  protocol := rq.protocol.val
  tos := rq.tos.val
  hopLimit := rq.hop_limit.map (·.val)
  dontFragment := rq.dont_fragment
  options := []
  payload := pay
  initializing := rq.initializing
  receiverLimit := none

/-- An owed ICMP frame `f` is ready for `Whole.Step.out`: within the 1280-octet
MTU and `sendLimit`, with TOS 0, carrying a valid unfragmented IPv4 datagram
when IPv4, and its next hop is a valid `FirstHop` with `CacheAfterSend`
preserving `PathsInv` from any `PathsInv` state. -/
def OwedFrameOk (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (f : StackBoundary.Frame) : Prop :=
  f.bytes.length ≤ 1280 ∧ f.tos = 0 ∧
  let is6 := decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6)
  let k := if is6 then Whole.key6 f.bytes else Whole.key4 f.bytes
  (is6 = false → ∃ d, ipv4Meaning f.bytes false true = some d ∧
    d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0) ∧
  ∀ st, PathsInv c st → FirstHop (hostOf c e4 e6) st k f.nextHop ∧
    ∃ st', CacheAfterSend (hostOf c e4 e6) st k f.nextHop st' ∧ PathsInv c st'

/-- Core invariant linking a non-reassembling `Ip` state `s` (`reasm.count = 0`)
to `RfcFormIpHost.Whole.State` `q` on memory `mem` and fixed host configuration
`(c, e4, e6)`. -/
structure IpInv {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) : Prop where
  memLaws : MemLaws mem
  cfgEq : s.host.config = c
  cfgOk : ConfigOk c e4 e6
  pmax : s.host.payload_max = (1260#u32, 1240#u32)
  addr4 : ∃ s4, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref s.host.v4 = ok s4 ∧
    s.host.v4_len.val ≤ s4.length ∧ s4.val.take s.host.v4_len.val = e4
  addr6 : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6 = ok s6 ∧
    s.host.v6_len.val ≤ s6.length ∧ s6.val.take s.host.v6_len.val = e6
  last4 : ∀ d nh, s.host.last4 = (d, some nh) →
    hop4Of c.gateway4 e4 d = some nh
  last6 : ∀ src dst nh, s.host.last6 = (src, dst, some nh) →
    e6.any (fun e => decide (e.address = src)) = true ∧ hop6Of c.gateway6 e6 dst = some nh
  noReasm : s.reasm.count = 0#usize ∧ s.reasm.earliest = core.num.U64.MAX ∧
    s.reasm.holding = 0#usize ∧ q.reasm = []
  owed : Owes mem s.host.icmp q.owed
  icmpSize : s.host.icmp.size.val ≤ 1280
  owedOk : ∀ f ∈ q.owed, OwedFrameOk c e4 e6 f
  limit : LimitInv s.host.limit q.errors6
  paths : PathsInv c q.paths
  sent4Unique : Ipv4IdentificationUnique (hostOf c e4 e6).mdl q.sent4
  noIpsec : q.ipsec = []
  defaults : c.any_ip = false ∧ s.host.routes4_len = 0#usize ∧ s.host.routes6_len = 0#usize

theorem sendLimit_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (st : HostPaths)
    (hok : ConfigOk c e4 e6) (k : PathKey) :
    st.sendLimit (hostOf c e4 e6) k = 1280 := by
  unfold HostPaths.sendLimit discovers
  cases h : k.ipv6 <;> simp [hostOf, hok.1]

theorem hnot_all1_of_not_broadcast (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (dst : U32)
    (hp31 : ∀ e ∈ e4, e.«prefix».val < 31)
    (hndb : (hostOf c e4 e6).broadcast4 (natBytes 4 dst.val) = false) :
    ∀ e ∈ e4, (e.address.bv &&& maskOf e.«prefix».val) = (dst.bv &&& maskOf e.«prefix».val) →
      (dst.bv ||| maskOf e.«prefix».val) ≠ BitVec.allOnes 32 := by
  intro e he hsame hall
  have hlt := hp31 e he
  have hdst_eq : dst.bv = directed e := by
    unfold directed
    have hsplit : dst.bv = (dst.bv &&& maskOf e.«prefix».val) ||| (dst.bv &&& ~~~maskOf e.«prefix».val) := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
      cases dst.bv[i] <;> cases (maskOf e.«prefix».val)[i] <;> rfl
    have hinv : dst.bv &&& ~~~maskOf e.«prefix».val = ~~~maskOf e.«prefix».val := by
      have h1 : (dst.bv ||| maskOf e.«prefix».val) &&& ~~~maskOf e.«prefix».val =
          BitVec.allOnes 32 &&& ~~~maskOf e.«prefix».val := by rw [hall]
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have h1i := congrArg (fun v : BitVec 32 => v[i]) h1
      simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_allOnes] at h1i ⊢
      cases hdb : dst.bv[i] <;> cases hmb : (maskOf e.«prefix».val)[i] <;> simp [hdb, hmb] at h1i ⊢
    rw [hsplit, ← hsame, hinv]
  have hval : dst.val = (directed e).toNat := by
    have : dst.bv.toNat = (directed e).toNat := congrArg BitVec.toNat hdst_eq
    exact this
  simp only [hostOf, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and] at hndb
  exact hndb e he hlt (by rw [hval])

/-! ## `pull`, `want`, `wake`, `prepare`, `emit`, `unsent` -/

theorem pull_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64) :
    Ip.Insts.Fictionet_coreLayerTakesAIpInputSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.pull
      mem s now = ok (.Nothing, s) := rfl

theorem want_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want mem s now rq = ok s := rfl

theorem wake_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 s q) :
    ∃ w : U64,
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w ∧
      (q.owed = [] → w.val = U64.max) ∧
      (q.owed ≠ [] → w.val = 0) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake reasm.Reassembly.wake
  have hlen : q.owed.length = s.host.icmp.len.val := hinv.owed.2.2.2.2.2.1
  by_cases hpos : s.host.icmp.len > 0#usize
  · have hgt : 0 < s.host.icmp.len.val := by scalar_tac
    refine ⟨0#u64, by simp [hpos], fun hnil => by rw [hnil] at hlen; simp at hlen; omega, fun _ => rfl⟩
  · have hz : s.host.icmp.len.val = 0 := by scalar_tac
    have hnil : q.owed = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨s.reasm.earliest, by simp [hpos],
      fun _ => by rw [hinv.noReasm.2.1]; simp [U64.max, U64.numBits]; rfl,
      fun hne => absurd hnil hne⟩

theorem expire_noop {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64) (hz : s.reasm.count = 0#usize) :
    Ip.expire mem s now = ok s := by
  unfold Ip.expire
  rw [Ip.expire_loop]
  have hn : ¬ (0#usize < s.reasm.count) := by rw [hz]; scalar_tac
  simp [hn]

theorem prepare_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (hinv : IpInv mem c e4 e6 s q) :
    ∃ o, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (o, s) ∧
      (q.owed = [] → o = none) ∧
      ∀ f rest, q.owed = f :: rest →
        ∃ hd, o = some hd ∧ hd.len.val = f.bytes.length ∧ hd.len.val ≤ 1280 ∧
          addrOf hd.requested.next_hop = f.nextHop ∧
          hd.requested.bytes.val = f.bytes.length ∧
          hd.requested.tos.val = f.tos ∧ hd.least.val = 0 := by
  obtain ⟨o, hfront, hnil, hcons⟩ := front_spec mem s.host.icmp q.owed hinv.owed
  have hexp := expire_noop mem s now hinv.noReasm.1
  have hprep : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (o, s) := by
    have hr4z : s.host.routes4_len = 0#usize := hinv.defaults.2.1
    have hr6z : s.host.routes6_len = 0#usize := hinv.defaults.2.2
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare reasm.Reassembly.wake
    rw [hr4z, hr6z]
    simp only [lift, show (0#usize ||| 0#usize) = 0#usize from by decide, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, bind_ok]
    split_ifs
    · rw [hexp]; simp [hfront]
    · simp [hfront]
  refine ⟨o, hprep, hnil, ?_⟩
  intro f rest hf
  obtain ⟨hd, rfl, hl, hsz, hnh, hby, htos, hleast⟩ := hcons f rest hf
  exact ⟨hd, rfl, hl, Nat.le_trans hsz hinv.icmpSize, hnh, hby, htos, hleast⟩

/-- Appending a single whole IPv4 datagram preserves `Ipv4IdentificationUnique`
when `t` is at or after all previous timestamps and its Identification is fresh
(or atomic DF). -/
theorem id_unique_append (mdl t : Nat) (sent4 : List (Nat × Ipv4Datagram)) (dg : Ipv4Datagram)
    (huniq : Ipv4IdentificationUnique mdl sent4)
    (hmono : ∀ p ∈ sent4, p.1 ≤ t)
    (hfresh : dg.header.df = false → ∀ p ∈ sent4, t < p.1 + mdl →
      p.2.header.identification.toNat ≠ dg.header.identification.toNat)
    (hmf : dg.header.mf = false) (hfo : dg.header.fragmentOffset.toNat = 0) :
    Ipv4IdentificationUnique mdl (sent4 ++ [(t, dg)]) := by
  refine ⟨huniq.1, ?_⟩
  intro i j t1 t2 d1 d2 hne hi hj hna1 hna2 hle hlt hsame
  have hatomic : dg.header.df = true → Ipv4Atomic dg := fun hdf => by
    unfold Ipv4Atomic; exact ⟨hdf, hmf, hfo⟩
  by_cases hi_in : i < sent4.length
  · rw [List.getElem?_append_left hi_in] at hi
    by_cases hj_in : j < sent4.length
    · rw [List.getElem?_append_left hj_in] at hj
      exact huniq.2 i j t1 t2 d1 d2 hne hi hj hna1 hna2 hle hlt hsame
    · rw [List.getElem?_append_right (by omega)] at hj
      have hj_eq : j - sent4.length = 0 := by
        cases h : j - sent4.length with
        | zero => rfl
        | succ k => simp [h] at hj
      simp only [hj_eq, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      have hdf : dg.header.df = false := by
        cases h : dg.header.df
        · rfl
        · exact absurd (hatomic h) hna2
      have hmem : (t1, d1) ∈ sent4 := List.mem_of_getElem? hi
      have hne_id := hfresh hdf (t1, d1) hmem hlt
      exact hne_id (congrArg BitVec.toNat hsame.2.2.2)
  · rw [List.getElem?_append_right (by omega)] at hi
    have hi_eq : i - sent4.length = 0 := by
      cases h : i - sent4.length with
      | zero => rfl
      | succ k => simp [h] at hi
    simp only [hi_eq, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    by_cases hj_in : j < sent4.length
    · rw [List.getElem?_append_left hj_in] at hj
      have hmem : (t2, d2) ∈ sent4 := List.mem_of_getElem? hj
      have hle2 := hmono (t2, d2) hmem
      have hteq : t = t2 := by omega
      have hdf : dg.header.df = false := by
        cases h : dg.header.df
        · rfl
        · exact absurd (hatomic h) hna1
      have hne_id := hfresh hdf (t2, d2) hmem (by have := huniq.1; omega)
      exact hne_id (congrArg BitVec.toNat hsame.2.2.2).symm
    · rw [List.getElem?_append_right (by omega)] at hj
      have hj_eq : j - sent4.length = 0 := by
        cases h : j - sent4.length with
        | zero => rfl
        | succ k => simp [h] at hj
      omega

theorem emit_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64) (t : Nat)
    (f : StackBoundary.Frame) (rest : List StackBoundary.Frame) (out : Slice U8)
    (hinv : IpInv mem c e4 e6 s q) (howed : q.owed = f :: rest)
    (hlen : out.length = f.bytes.length)
    (hmono : ∀ p ∈ q.sent4, p.1 ≤ t)
    (hfresh : ∀ d, ipv4Meaning f.bytes false true = some d → d.header.df = false →
      ∀ p ∈ q.sent4, t < p.1 + (hostOf c e4 e6).mdl →
        p.2.header.identification.toNat ≠ d.header.identification.toNat) :
    ∃ s' out' q',
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit mem s now out = ok (s', out') ∧
      out'.length = f.bytes.length ∧
      wire out'.val = f.bytes ∧
      Whole.Step (hostOf c e4 e6) ipChoices q (.out t f) q' ∧
      IpInv mem c e4 e6 s' q' ∧
      s'.host.limit.last = s.host.limit.last ∧
      (∀ p ∈ q'.sent4, p.1 ≤ t) := by
  have howed_mem : f ∈ q.owed := by rw [howed]; exact List.mem_cons_self
  obtain ⟨hflen, hftos, hfv4, hfhop⟩ := hinv.owedOk f howed_mem
  obtain ⟨q_icmp, out', hpop, hout_len, hout_wire, howes', hcnt, hsz⟩ :=
    pop_into_spec mem s.host.icmp f rest out (howed ▸ hinv.owed) hlen
  obtain ⟨hfh, paths', hcache, hpaths'⟩ := hfhop q.paths hinv.paths
  let s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb := { s with host := { s.host with icmp := q_icmp } }
  have hemit : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit mem s now out =
      ok (s', out') := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
    rw [hpop]; simp [s']
  by_cases his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true
  · let q' : Whole.State :=
      { q with owed := rest, paths := paths',
               sent6 := q.sent6 ++ [(source6 f.bytes, destination6 f.bytes)] }
    have hstep : Whole.Step (hostOf c e4 e6) ipChoices q (.out t f) q' := by
      refine ⟨rest, paths', howed, ?_, ?_, hfh, hcache, ?_⟩
      · simp [his6, hostOf, hinv.cfgOk.1, hflen]
      · rw [sendLimit_hostOf c e4 e6 q.paths hinv.cfgOk]; exact hflen
      · simp [his6, q']
    have hinv' : IpInv mem c e4 e6 s' q' :=
      { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
        pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
        last4 := hinv.last4, last6 := hinv.last6, noReasm := hinv.noReasm, owed := howes',
        icmpSize := by rw [hsz]; exact hinv.icmpSize,
        owedOk := fun x hx => hinv.owedOk x (by rw [howed]; exact List.mem_cons_of_mem _ hx),
        limit := hinv.limit, paths := hpaths', sent4Unique := hinv.sent4Unique,
        noIpsec := hinv.noIpsec, defaults := hinv.defaults }
    exact ⟨s', out', q', hemit, hout_len, hout_wire, hstep, hinv', rfl, hmono⟩
  · have his6_f : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false :=
      Bool.eq_false_iff.mpr his6
    obtain ⟨dg, hdg, hmf, hfo⟩ := hfv4 his6_f
    have huniq' : Ipv4IdentificationUnique (hostOf c e4 e6).mdl (q.sent4 ++ [(t, dg)]) :=
      id_unique_append _ t q.sent4 dg hinv.sent4Unique hmono (hfresh dg hdg) hmf hfo
    let q' : Whole.State :=
      { q with owed := rest, paths := paths', sent4 := q.sent4 ++ [(t, dg)] }
    have hstep : Whole.Step (hostOf c e4 e6) ipChoices q (.out t f) q' := by
      refine ⟨rest, paths', howed, ?_, ?_, hfh, hcache, ?_⟩
      · simp [his6_f, hostOf, hinv.cfgOk.1, hflen]
      · rw [sendLimit_hostOf c e4 e6 q.paths hinv.cfgOk]; exact hflen
      · simp only [his6_f, Bool.false_eq_true, ↓reduceIte]
        exact ⟨dg, hdg, by simpa [hfo] using huniq', by simp [q', hfo]⟩
    have hinv' : IpInv mem c e4 e6 s' q' :=
      { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
        pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
        last4 := hinv.last4, last6 := hinv.last6, noReasm := hinv.noReasm, owed := howes',
        icmpSize := by rw [hsz]; exact hinv.icmpSize,
        owedOk := fun x hx => hinv.owedOk x (by rw [howed]; exact List.mem_cons_of_mem _ hx),
        limit := hinv.limit, paths := hpaths', sent4Unique := huniq',
        noIpsec := hinv.noIpsec, defaults := hinv.defaults }
    refine ⟨s', out', q', hemit, hout_len, hout_wire, hstep, hinv', rfl, ?_⟩
    intro p hp
    simp only [q', List.mem_append, List.mem_singleton] at hp
    rcases hp with hm | rfl
    · exact hmono p hm
    · exact le_refl t

theorem unsent_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (why : fictionet_interface_datagrams.SendRefusal)
    (f : StackBoundary.Frame) (rest : List StackBoundary.Frame)
    (hinv : IpInv mem c e4 e6 s q) (howed : q.owed = f :: rest)
    (hwhy : why = .LocalNetwork) :
    ∃ s' q',
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem s now why = ok s' ∧
      Whole.Step (hostOf c e4 e6) ipChoices q (.outUnsent f (sendRefusalOf why)) q' ∧
      IpInv mem c e4 e6 s' q' ∧
      s'.host.limit.last = s.host.limit.last ∧
      q'.sent4 = q.sent4 := by
  obtain ⟨q_icmp, hpop, howes', hcnt, hsz⟩ := pop_spec mem s.host.icmp f rest (howed ▸ hinv.owed)
  let s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb := { s with host := { s.host with icmp := q_icmp } }
  let q' : Whole.State := { q with owed := rest }
  have hunsent : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem s now why =
      ok s' := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
    rw [hpop]; simp [s']
  have howed_mem : f ∈ q.owed := by rw [howed]; exact List.mem_cons_self
  have hfh := ((hinv.owedOk f howed_mem).2.2.2 q.paths hinv.paths).1
  have hstep : Whole.Step (hostOf c e4 e6) ipChoices q (.outUnsent f (sendRefusalOf why)) q' :=
    ⟨by rw [hwhy]; rfl, rest, howed, hfh, rfl⟩
  have hinv' : IpInv mem c e4 e6 s' q' :=
    { memLaws := hinv.memLaws
      cfgEq := hinv.cfgEq
      cfgOk := hinv.cfgOk
      pmax := hinv.pmax
      addr4 := hinv.addr4
      addr6 := hinv.addr6
      last4 := hinv.last4
      last6 := hinv.last6
      noReasm := hinv.noReasm
      owed := howes'
      icmpSize := by rw [hsz]; exact hinv.icmpSize
      owedOk := fun x hx => hinv.owedOk x (by rw [howed]; exact List.mem_cons_of_mem _ hx)
      limit := hinv.limit
      paths := hinv.paths
      sent4Unique := hinv.sent4Unique
      noIpsec := hinv.noIpsec
      defaults := hinv.defaults }
  exact ⟨s', q', hunsent, hstep, hinv', rfl, rfl⟩

/-! ## Universal recoverability and finished states -/

private theorem drain_owed (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (hok : ConfigOk c e4 e6) :
    ∀ (fs : List StackBoundary.Frame) (t : Nat) (l : List Whole.Ev) (q : Whole.State),
      Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6) ipChoices) l q →
      q.owed = fs → q.reasm = [] → PathsInv c q.paths →
      Ipv4IdentificationUnique (hostOf c e4 e6).mdl q.sent4 →
      (∀ p ∈ q.sent4, p.1 ≤ t) →
      (∀ f ∈ fs, OwedFrameOk c e4 e6 f) →
      ∃ ext q',
        Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6) ipChoices) (l ++ ext) q' ∧
        (∀ e ∈ ext, (Whole.whole (hostOf c e4 e6) ipChoices).Own e) ∧
        (∀ e ∈ ext, ∀ t', (Whole.whole (hostOf c e4 e6) ipChoices).time e = some t' → t ≤ t') ∧
        q'.owed = [] ∧ q'.reasm = [] := by
  intro fs
  induction fs with
  | nil =>
    intro t l q hrun hnil hreasm _ _ _ _
    exact ⟨[], q, by simpa using hrun, (fun _ h => by cases h), (fun _ h => by cases h), hnil, hreasm⟩
  | cons f rest ih =>
    intro t l q hrun hcons hreasm hpaths huniq hmono hokfs
    obtain ⟨hflen, _, hfv4, hfhop⟩ := hokfs f List.mem_cons_self
    obtain ⟨hfh, paths', hcache, hpaths'⟩ := hfhop q.paths hpaths
    let t1 := t + (hostOf c e4 e6).mdl
    have hstep_ex : ∃ q1, Whole.Step (hostOf c e4 e6) ipChoices q (.out t1 f) q1 ∧
        q1.owed = rest ∧ q1.reasm = [] ∧ PathsInv c q1.paths ∧
        Ipv4IdentificationUnique (hostOf c e4 e6).mdl q1.sent4 ∧
        (∀ p ∈ q1.sent4, p.1 ≤ t1) := by
      by_cases his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true
      · let q1 : Whole.State :=
          { q with owed := rest, paths := paths',
                   sent6 := q.sent6 ++ [(source6 f.bytes, destination6 f.bytes)] }
        refine ⟨q1, ⟨rest, paths', hcons, ?_, ?_, hfh, hcache, by simp [his6, q1]⟩,
          rfl, hreasm, hpaths', huniq, fun p hp => Nat.le_trans (hmono p hp) (Nat.le_add_right _ _)⟩
        · simp [his6, hostOf, hok.1, hflen]
        · rw [sendLimit_hostOf c e4 e6 q.paths hok]; exact hflen
      · have his6_f : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false :=
          Bool.eq_false_iff.mpr his6
        obtain ⟨dg, hdg, hmf, hfo⟩ := hfv4 his6_f
        have huniq1 : Ipv4IdentificationUnique (hostOf c e4 e6).mdl (q.sent4 ++ [(t1, dg)]) :=
          id_unique_append _ t1 q.sent4 dg huniq
            (fun p hp => Nat.le_trans (hmono p hp) (Nat.le_add_right _ _))
            (fun _ p hp hlt => by have := hmono p hp; omega)
            hmf hfo
        let q1 : Whole.State := { q with owed := rest, paths := paths', sent4 := q.sent4 ++ [(t1, dg)] }
        refine ⟨q1, ⟨rest, paths', hcons, ?_, ?_, hfh, hcache, ?_⟩,
          rfl, hreasm, hpaths', huniq1, ?_⟩
        · simp [his6_f, hostOf, hok.1, hflen]
        · rw [sendLimit_hostOf c e4 e6 q.paths hok]; exact hflen
        · simp only [his6_f, Bool.false_eq_true, ↓reduceIte]
          exact ⟨dg, hdg, by simpa [hfo] using huniq1, by simp [q1, hfo]⟩
        · intro p hp
          simp only [q1, List.mem_append, List.mem_singleton] at hp
          rcases hp with hm | rfl
          · exact Nat.le_trans (hmono p hm) (Nat.le_add_right _ _)
          · exact le_refl t1
    obtain ⟨q1, hstep, ho1, hr1, hp1, hu1, hm1⟩ := hstep_ex
    have hrun1 : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6) ipChoices)
        (l ++ [.out t1 f]) q1 := Machines.Rfc.Runs.snoc hrun hstep
    obtain ⟨ext, q', hrun', hown, htime, ho', hr'⟩ :=
      ih t1 (l ++ [.out t1 f]) q1 hrun1 ho1 hr1 hp1 hu1 hm1
        (fun x hx => hokfs x (List.mem_cons_of_mem _ hx))
    refine ⟨.out t1 f :: ext, q', ?_, ?_, ?_, ho', hr'⟩
    · simpa [List.append_assoc] using hrun'
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | hm
      · exact ⟨rfl, rfl⟩
      · exact hown e hm
    · intro e he t' ht'
      simp only [List.mem_cons] at he
      rcases he with rfl | hm
      · simp only [Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'
        subst ht'; exact Nat.le_add_right _ _
      · exact Nat.le_trans (Nat.le_add_right _ _) (htime e hm t' ht')

/-- Every `IpInv` state reachable by `l` is `Recoverable` at EVERY time `t` at or
after all recorded `q.sent4` timestamps, because all owed ICMP frames can be
drained via `.out` steps separated by `mdl`. -/
theorem recoverable_always {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (l : List Whole.Ev) (q : Whole.State)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6) ipChoices) l q)
    (hinv : IpInv mem c e4 e6 s q) (t : Nat) (hmono : ∀ p ∈ q.sent4, p.1 ≤ t) :
    (Whole.whole (hostOf c e4 e6) ipChoices).Recoverable l t := by
  obtain ⟨ext, q', hrun', hown, htime, ho', hr'⟩ :=
    drain_owed c e4 e6 hinv.cfgOk q.owed t l q hrun rfl hinv.noReasm.2.2.2 hinv.paths
      hinv.sent4Unique hmono hinv.owedOk
  exact ⟨ext, hown, htime, ⟨q', hrun', ho', hr'⟩⟩

theorem finished_of_nil {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (l : List Whole.Ev) (q : Whole.State)
    (hrun : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6) ipChoices) l q)
    (hinv : IpInv mem c e4 e6 s q) (hnil : q.owed = []) :
    (Whole.whole (hostOf c e4 e6) ipChoices).Finished l :=
  ⟨q, hrun, hnil, hinv.noReasm.2.2.2⟩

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

/-- When `ipv4.write` succeeds on `out` with the parameters of `rq`, the resulting
datagram satisfies `Ipv4Built`. -/
private theorem ipv4_built_of_write (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (hok : ConfigOk c e4 e6)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (s d : Std.Array U8 4#usize)
    (out : Slice U8) (id : U16) (clockMs : Nat)
    (hsrc_eq : rq.source = .V4 s) (hdst_eq : rq.destination = .V4 d)
    (h20 : 20 ≤ out.length) (hmax : out.length ≤ 65535)
    (httl : (rq.hop_limit.getD c.hop_limit).val ≠ 0)
    (hsrc_ok : ((core.num.U32.from_be_bytes s).val / 2 ^ 24 = 0 ∧ rq.initializing = true) ∨
      ((core.num.U32.from_be_bytes s).val / 2 ^ 24 ≠ 0 ∧
        e4.any (fun e => e.address == core.num.U32.from_be_bytes s) = true))
    (hdst_nz : (core.num.U32.from_be_bytes d).val / 2 ^ 24 ≠ 0)
    (hdst_nlb : (core.num.U32.from_be_bytes d).val / 2 ^ 24 ≠ 127) :
    ∃ out' dg,
      fictionet_proto_ip.ipv4.write out
        { tos := rq.tos, identification := id, dont_fragment := rq.dont_fragment,
          ttl := rq.hop_limit.getD c.hop_limit, protocol := rq.protocol,
          source := core.num.U32.from_be_bytes s, destination := core.num.U32.from_be_bytes d } =
        ok (true, out') ∧
      out'.length = out.length ∧
      out'.val.drop 20 = out.val.drop 20 ∧
      Ipv4Encodes dg (wire out'.val) ∧
      dg.header.totalLength.toNat = out.length ∧
      dg.header.identification.toNat = id.val ∧
      dg.header.tos.toNat = rq.tos.val ∧
      dg.header.df = rq.dont_fragment ∧
      dg.header.mf = false ∧
      dg.header.fragmentOffset.toNat = 0 ∧
      Ipv4Built (hostOf c e4 e6) clockMs (sendOf rq (wire (out.val.drop 20))) dg := by
  let o : fictionet_proto_ip.ipv4.Outgoing :=
    { tos := rq.tos, identification := id, dont_fragment := rq.dont_fragment,
      ttl := rq.hop_limit.getD c.hop_limit, protocol := rq.protocol,
      source := core.num.U32.from_be_bytes s, destination := core.num.U32.from_be_bytes d }
  obtain ⟨⟨flag, out'⟩, hw, hspec⟩ := ok_of_spec (Ipv4Write.ipv4_header_write out o)
  have hflag : flag = true := by
    cases flag with
    | true => rfl
    | false => exact absurd ⟨h20, hmax⟩ hspec.2
  subst hflag
  obtain ⟨_, _, hlen', hdrop_w, dg, henc, _, htot, htos, hid, _, hdf, hmf, hfo, httl', hproto,
    hsrc_n, hdst_n, hopts, hpay⟩ := hspec
  dsimp only [o] at hsrc_n hdst_n httl' htos hid hproto hdf
  -- Recover U8-level drop equality from `write_spec`:
  have hdrop_u8 : out'.val.drop 20 = out.val.drop 20 := by
    obtain ⟨⟨fl2, o2⟩, hw2, hfl2, _, t1, t0, i1, i0, f1, f0, c0, c1, S, D, hval2, _, _, _, hS, hD, _⟩ :=
      ok_of_spec (Ipv4Write.write_spec out o h20 hmax)
    rw [hw] at hw2
    simp only [ok.injEq, Prod.mk.injEq] at hw2
    obtain ⟨_, rfl⟩ := hw2
    rw [hval2, List.drop_left' (by simp [Ipv4Encode.hdrList, hS, hD])]
  have hvalid := hostOf_valid c e4 e6 hok
  set src32 := core.num.U32.from_be_bytes s
  set dst32 := core.num.U32.from_be_bytes d
  have hdg_src : dg.header.src = addr4 (wire s.val) := by
    rw [← u32_from_be_bytes_wire s, addr4_natBytes]
    exact BitVec.eq_of_toNat_eq hsrc_n
  have hdg_dst : dg.header.dst = addr4 (wire d.val) := by
    rw [← u32_from_be_bytes_wire d, addr4_natBytes]
    exact BitVec.eq_of_toNat_eq hdst_n
  have httl_eq : (rq.hop_limit.getD c.hop_limit).val =
      (rq.hop_limit.map (·.val)).getD (hostOf c e4 e6).defaultTtl := by
    cases rq.hop_limit <;> simp [hostOf]
  have hmay : Ipv4HostMaySend (hostAddresses (hostOf c e4 e6)) rq.initializing
      true false dg := by
    refine ⟨by omega, ?_, ?_, ?_, fun h => Bool.noConfusion h⟩
    · rcases hsrc_ok with ⟨hs0, hinit⟩ | ⟨hsnz, hheld⟩
      · right
        refine ⟨hinit, ?_⟩
        unfold v4IsThisNetwork
        rw [hsrc_n]; omega
      · left
        have hloc : (hostOf c e4 e6).local4 (natBytes 4 src32.val) = true := by
          simp only [hostOf, List.any_eq_true, beq_iff_eq] at hheld ⊢
          obtain ⟨e, he, haddr⟩ := hheld
          exact ⟨e, he, by rw [haddr]⟩
        obtain ⟨_, h0, h127, h224, hnb⟩ := hvalid.local4 _ hloc
        have hnat_eq : natBytes 4 dg.header.src.toNat = natBytes 4 src32.val := by rw [hsrc_n]
        have hb0 : byteAt (natBytes 4 src32.val) 0 = src32.val / 16777216 :=
          byte0_natBytes4 _ (u32_lt _)
        refine ⟨by simp only [hostAddresses, hnat_eq, hloc], ?_, ?_, ?_, ?_⟩
        · unfold v4IsThisNetwork; rw [hsrc_n]; omega
        · unfold v4IsLimitedBroadcast; rw [hsrc_n]; rw [hb0] at h224; omega
        · simp only [hostAddresses, hnat_eq, hnb]; decide
        · unfold v4IsMulticast; rw [hsrc_n]; rw [hb0] at h224; omega
    · unfold v4IsThisNetwork; rw [hdst_n]; omega
    · intro _
      refine ⟨?_, ?_⟩
      · unfold v4IsLoopback
        rw [hsrc_n]
        rcases hsrc_ok with ⟨hs0, _⟩ | ⟨_, hheld⟩
        · omega
        · have hloc : (hostOf c e4 e6).local4 (natBytes 4 src32.val) = true := by
            simp only [hostOf, List.any_eq_true, beq_iff_eq] at hheld ⊢
            obtain ⟨e, he, haddr⟩ := hheld; exact ⟨e, he, by rw [haddr]⟩
          have h127 := (hvalid.local4 _ hloc).2.2.1
          rw [byte0_natBytes4 _ (u32_lt _)] at h127; omega
      · unfold v4IsLoopback; rw [hdst_n]; omega
  obtain ⟨time, horig⟩ := originatedOptions_nil (addr4 (wire s.val)) clockMs
  have hbuilt : Ipv4Built (hostOf c e4 e6) clockMs (sendOf rq (wire (out.val.drop 20))) dg := by
    have hs_len : (wire s.val).length = 4 := by rw [wire_length]; exact s.property
    have hd_len : (wire d.val).length = 4 := by rw [wire_length]; exact d.property
    refine ⟨by simp [sendOf, hdst_eq], by simp [sendOf, hsrc_eq, addrOf, hs_len],
      by simp [sendOf, hdst_eq, addrOf, hd_len], by simp [sendOf, hsrc_eq, addrOf, hdg_src],
      by simp [sendOf, hdst_eq, addrOf, hdg_dst], by simp [sendOf, hproto], by simp [sendOf, htos],
      by simp [sendOf, httl', httl_eq], by simp [sendOf, hdf], hmf, hfo,
      by simp [sendOf, hpay, wire_eq],
      ⟨[], time, requestOptions4_nil, by simp [sendOf, hsrc_eq, addrOf, hopts]; exact horig⟩,
      ⟨wire out'.val, henc⟩, by simp [sendOf, hdst_eq, addrOf]; exact hmay⟩
  exact ⟨out', dg, hw, hlen', hdrop_u8, henc, htot, hid, htos, hdf, hmf, hfo, hbuilt⟩

/-- `ipv6::write` produces an `Ipv6Built` frame when the header checks pass. -/
private theorem ipv6_built_of_write (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (_hok : ConfigOk c e4 e6)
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
    (hs_ok : ((core.num.U128.from_be_bytes s).val = 0 ∧ rq.initializing = true) ∨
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
      Ipv6Built (hostOf c e4 e6) (sendOf rq (wire (out.val.drop 40)))
        ⟨natBytes 16 nh.val, wire out'.val, rq.tos.val⟩ := by
  let h : fictionet_proto_ip.ipv6.Outgoing :=
    { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
      hop_limit := rq.hop_limit.getD c.hop_limit,
      source := core.num.U128.from_be_bytes s, destination := core.num.U128.from_be_bytes d }
  obtain ⟨⟨flag, out'⟩, hw, hspec⟩ :=
    ok_of_spec (Ipv6Write.ipv6_header_write (protocolConfig6 (hostOf c e4 e6)) out h)
  have hflag : flag = true := by
    cases flag with
    | true => rfl
    | false => exact absurd ⟨h40, hmax, by simp [h]⟩ hspec.2
  subst hflag
  obtain ⟨_, _, _, hlen', hdrop_w, hv6, htc', hfl', hpl', hnh', hhl', hsrc', hdst', henc_fn⟩ := hspec
  dsimp only at hlen' hdrop_w hv6 htc' hfl' hpl' hnh' hhl' hsrc' hdst' henc_fn
  -- Recover U8-level drop equality from `ipv6_write_ok`:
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
  have hrec : h.next_header.val = nhIcmpv6 ∨ (protocolConfig6 (hostOf c e4 e6)).recognizesUpper h.next_header.val = true := by
    by_cases h58 : rq.protocol.val = 58
    · exact Or.inl h58
    · right; simp [protocolConfig6, hostOf, h, h58, hp50, hp51]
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
      (rq.hop_limit.map (·.val)).getD (hostOf c e4 e6).defaultHopLimit := by
    cases rq.hop_limit <;> simp [hostOf]
  have hmay : Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6)) true pk.header := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rcases hs_ok with ⟨hs0, _⟩ | ⟨_, hheld⟩
      · exact Or.inr (Or.inl (by rw [pksrc, hs0]; rfl))
      · left
        simp only [nodeAddresses, hostOf, List.any_eq_true, beq_iff_eq] at hheld ⊢
        obtain ⟨e, he, haddr⟩ := hheld
        exact ⟨e, he, by rw [pksrc, haddr]⟩
    · simp only [v6IsMulticast, pksrc, decide_eq_false_iff_not]; exact hsmc
    · simp only [v6Unspecified, pkdst]; exact hd0
    · simp only [v6IsMulticast, v6MulticastScope, pkdst, decide_eq_true_eq]
      exact hdmc
    · intro _; simp only [v6Loopback, pksrc, pkdst]; exact ⟨hs1, hd1⟩
  have hunspec : unspecified6 (wire s.val) = true → rq.initializing = true := by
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
    · exact hinit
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
  have hbuilt : Ipv6Built (hostOf c e4 e6) (sendOf rq (wire (out.val.drop 40)))
      ⟨natBytes 16 nh.val, wire out'.val, rq.tos.val⟩ := by
    have hs_len : (wire s.val).length = 16 := by rw [wire_length]; exact s.property
    have hd_len : (wire d.val).length = 16 := by rw [wire_length]; exact d.property
    refine ⟨by simp [sendOf, hdst_eq], by simp [sendOf, hsrc_eq, addrOf, hs_len],
      by simp [sendOf, hdst_eq, addrOf, hd_len], by simp [sendOf, hsrc_eq, addrOf]; exact hunspec,
      pk, 40, henc, hmay, by simp [sendOf, pktail], by simp [sendOf, slice],
      fun _ => ⟨pkexts, rfl⟩, by simp [sendOf, hsrc_eq, addrOf, hpk_src],
      by simp [sendOf, hdst_eq, addrOf, hpk_dst], by simp [sendOf, pktc],
      by simp [sendOf, pkhl, hhl_eq], by simp [sendOf, pkbody, wire_eq],
      by simp [sendOf]⟩
  exact ⟨out', hw, hlen', hdrop_u8, hsrc6_eq, hdst6_eq, htc6_eq, hnh6_eq, hbuilt⟩

/-- No IPv6 packet with `Ipv6Encodes` can have an extension header, No Next Header,
or IPsec protocol as its `.upper` tail, and the upper-layer offset is at least the
starting position `pos`. -/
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

/-! ## `SendOk` (the honest send-path hypotheses) and `header` + `wrap` -/

/-- Exact send-request hypotheses under which `Ip.header` and `Ip.wrap` refine
`Whole.Step.send4` / `Whole.Step.send6` (every conjunct corresponds to a real
gap documented in `IpLayerGaps.lean`):
* payload length fits in IPv4/IPv6 length field (`≤ 65515` for IPv4, `≤ 65535`
  for IPv6) so `TooLarge` refusals have a buildable datagram (`SendResultUp4`/`6`);
* IPv4: on matching V4/V4 endpoints, non-link-local, non-directed-broadcast, and
  uniform-subnet condition (`firstHop4_of_hop4`);
* IPv6: no RSVP protocol 46 (`layers/ip` writes no Hop-by-Hop Router Alert),
  no unheld non-zero source (which returns `Sending::Later` with no wake), and
  `dontFragment = true` only when `Arguments`/`NoRoute` does not apply
  (`Ipv6DontFragmentHonored`). -/
def SendOk (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) : Prop :=
  match rq.destination with
  | .V4 d =>
    rq.payload.val ≤ 65515 ∧
    match rq.source with
    | .V4 s =>
      let src := core.num.U32.from_be_bytes s
      let dst := core.num.U32.from_be_bytes d
      linkLocal4 (natBytes 4 src.val) = false ∧
      linkLocal4 (natBytes 4 dst.val) = false ∧
      (hostOf c e4 e6).broadcast4 (natBytes 4 dst.val) = false ∧
      (e4.any (fun e => decide ((e.address.bv &&& maskOf e.«prefix».val) =
          (dst.bv &&& maskOf e.«prefix».val)))) =
        ((hostOf c e4 e6).local4 (natBytes 4 src.val) &&
          sameNet4 (hostOf c e4 e6) (natBytes 4 src.val) (natBytes 4 dst.val)) ∧
      (∀ e ∈ e4, (e.address.bv &&& maskOf e.«prefix».val) = (dst.bv &&& maskOf e.«prefix».val) →
        (dst.bv ||| maskOf e.«prefix».val) ≠ BitVec.allOnes 32)
    | .V6 _ => True
  | .V6 d =>
    rq.payload.val ≤ 65535 ∧
    rq.protocol.val ≠ 46 ∧
    (match rq.source with
      | .V6 s =>
        let src := core.num.U128.from_be_bytes s
        src = 0#u128 ∨ e6.any (fun e => e.address == src) = true
      | .V4 _ => True) ∧
    (rq.dont_fragment = true →
      (∃ s, rq.source = .V6 s ∧
        rq.protocol.val ≠ 0 ∧ rq.protocol.val ≠ 43 ∧ rq.protocol.val ≠ 44 ∧
        rq.protocol.val ≠ 50 ∧ rq.protocol.val ≠ 51 ∧ rq.protocol.val ≠ 59 ∧
        rq.protocol.val ≠ 60 ∧
        let dst := core.num.U128.from_be_bytes d
        let src := core.num.U128.from_be_bytes s
        dst ≠ 0#u128 ∧ dst ≠ 1#u128 ∧
        ¬ (dst.val / 2 ^ 120 = 255 ∧ (dst.val / 2 ^ 112) % 16 = 0) ∧
        src ≠ 1#u128 ∧ src.val / 2 ^ 120 ≠ 255 ∧
        (src = 0#u128 → rq.initializing = true) ∧
        (hop6Of c.gateway6 e6 dst).isSome))

private theorem chainHasFragment_nonext (nh : Nat) (b : Bytes)
    (n0 : nh ≠ 0) (n43 : nh ≠ 43) (n44 : nh ≠ 44) (n51 : nh ≠ 51) (n60 : nh ≠ 60) :
    chainHasFragment nh b = false := by
  unfold chainHasFragment
  simp [nhFragment, nhHopByHop, nhRouting, nhDestination, nhAuth, n0, n43, n44, n51, n60]

private theorem wrap4_no_routes {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (sa da : Std.Array U8 4#usize) (now : U64) (out out' : Slice U8)
    (hinv : IpInv mem c e4 e6 s q)
    (hsrc_eq : rq.source = .V4 sa) (hdst_eq : rq.destination = .V4 da)
    (hw : fictionet_proto_ip.ipv4.write out
        { tos := rq.tos, identification := s.host.identification,
          dont_fragment := rq.dont_fragment, ttl := rq.hop_limit.getD c.hop_limit,
          protocol := rq.protocol, source := core.num.U32.from_be_bytes sa,
          destination := core.num.U32.from_be_bytes da } = ok (true, out')) :
    ∃ host_new : Host M A4 A6 R4 R6 Sl Re Ms Mb,
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem s now rq out =
        ok ({ s with host := { host_new with identification := core.num.U16.wrapping_add s.host.identification 1#u16 } }, out') ∧
      host_new.routes4_len = s.host.routes4_len ∧
      host_new.routes6_len = s.host.routes6_len ∧
      (host_new.config = s.host.config ∧ host_new.payload_max = s.host.payload_max ∧
       host_new.v4 = s.host.v4 ∧ host_new.v4_len = s.host.v4_len ∧
       host_new.v6 = s.host.v6 ∧ host_new.v6_len = s.host.v6_len ∧
       host_new.last6 = s.host.last6 ∧ host_new.icmp = s.host.icmp ∧ host_new.limit = s.host.limit) ∧
      (∀ d' nh', host_new.last4 = (d', some nh') → hop4Of c.gateway4 e4 d' = some nh') := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hcfg := hinv.cfgEq
  have hr4_0 : ¬ (s.host.routes4_len > 0#usize) := by rw [hinv.defaults.2.1]; scalar_tac
  have hr6_0 : ¬ (s.host.routes6_len > 0#usize) := by rw [hinv.defaults.2.2]; scalar_tac
  let dst32 := core.num.U32.from_be_bytes da
  obtain ⟨host_new, hhost_step, hhost_id, hhost_r4, hhost_r6, hhost_eq, hlast_inv⟩ :
      ∃ hn : Host M A4 A6 R4 R6 Sl Re Ms Mb,
        (if (s.host.last4.1 != dst32) = true then
          Host.cache_hop4 mem s.host dst32
         else ok s.host) = ok hn ∧
        hn.identification = s.host.identification ∧
        hn.routes4_len = s.host.routes4_len ∧
        hn.routes6_len = s.host.routes6_len ∧
        (hn.config = s.host.config ∧ hn.payload_max = s.host.payload_max ∧
         hn.v4 = s.host.v4 ∧ hn.v4_len = s.host.v4_len ∧
         hn.v6 = s.host.v6 ∧ hn.v6_len = s.host.v6_len ∧
         hn.last6 = s.host.last6 ∧ hn.icmp = s.host.icmp ∧ hn.limit = s.host.limit) ∧
        (∀ d' nh', hn.last4 = (d', some nh') → hop4Of c.gateway4 e4 d' = some nh') := by
    by_cases hne_l : (s.host.last4.1 != dst32) = true
    · obtain ⟨o1, ho1, ho1v⟩ :=
        ok_of_spec (next_hop4_v4_at_spec mem s.host s4 hs4 hs4le hinv.defaults.2.1 dst32 s.host.now)
      rw [hcfg, hs4eq] at ho1v
      have hcache_ok : Host.cache_hop4 mem s.host dst32 =
          ok { s.host with last4 := (dst32, o1), last4_until := core.num.U64.MAX } := by
        unfold Host.cache_hop4
        rw [ho1, bind_ok]
        simp only [hr4_0, ↓reduceIte]
      refine ⟨{ s.host with last4 := (dst32, o1), last4_until := core.num.U64.MAX },
        by simp [hne_l, hcache_ok], rfl, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
      intro d' nh' heq'
      injection heq' with hd' hnh'
      subst hd'; rw [ho1v] at hnh'; exact hnh'
    · exact ⟨s.host, by simp [hne_l], rfl, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hinv.last4⟩
  refine ⟨host_new, ?_, hhost_r4, hhost_r6, hhost_eq, hlast_inv⟩
  have hstep0 : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
      mem s now rq out = (do
        let host ←
          if (s.host.last4.1 != dst32) = true then
            Host.cache_hop4 mem s.host dst32
          else ok s.host
        let i2 ← lift (core.num.U16.wrapping_add host.identification 1#u16)
        let (_, out1) ←
          fictionet_proto_ip.ipv4.write out
            { tos := rq.tos, identification := host.identification,
              dont_fragment := rq.dont_fragment, ttl := rq.hop_limit.getD c.hop_limit,
              protocol := rq.protocol, source := core.num.U32.from_be_bytes sa,
              destination := dst32 }
        ok ({ s with host := { host with identification := i2 } }, out1)) := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
    cases hhl : rq.hop_limit with
    | none =>
      simp only [bind_ok, hsrc_eq, hdst_eq, lift, Option.getD_none]
      have hhl_eq : s.host.config.hop_limit = c.hop_limit := by rw [hcfg]
      rw [hhl_eq]; rfl
    | some h =>
      simp only [bind_ok, hsrc_eq, hdst_eq, lift, Option.getD_some]
      rfl
  rw [hstep0, hhost_step, bind_ok, hhost_id]
  simp only [lift, bind_ok]
  rw [hw, bind_ok]; rfl

private theorem wrap6_no_routes {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (sa da : Std.Array U8 16#usize) (now : U64) (out out' : Slice U8)
    (hinv : IpInv mem c e4 e6 s q)
    (hsrc_eq : rq.source = .V6 sa) (hdst_eq : rq.destination = .V6 da)
    (hw : fictionet_proto_ip.ipv6.write out
        { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
          hop_limit := rq.hop_limit.getD c.hop_limit, source := core.num.U128.from_be_bytes sa,
          destination := core.num.U128.from_be_bytes da } = ok (true, out')) :
    ∃ last6_new : U128 × U128 × Option U128,
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem s now rq out =
        ok ({ s with host := { s.host with last6 := last6_new } }, out') ∧
      (∀ src' dst' nh', last6_new = (src', dst', some nh') →
        e6.any (fun e => decide (e.address = src')) = true ∧
        hop6Of c.gateway6 e6 dst' = some nh') := by
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := hinv.addr6
  have hcfg := hinv.cfgEq
  have hr4_0 : ¬ (s.host.routes4_len > 0#usize) := by rw [hinv.defaults.2.1]; scalar_tac
  have hr6_0 : ¬ (s.host.routes6_len > 0#usize) := by rw [hinv.defaults.2.2]; scalar_tac
  let src128 := core.num.U128.from_be_bytes sa
  let dst128 := core.num.U128.from_be_bytes da
  obtain ⟨last6_new, hlast6_step, hlast6_inv⟩ :
      ∃ l6 : U128 × U128 × Option U128,
        (if (s.host.last6.1 != src128) || (s.host.last6.2.1 != dst128) then do
          let o1 ← Host.next_hop6_v6 mem s.host src128 dst128
          ok (src128, dst128, o1, s.host.last6_until)
         else ok (s.host.last6.1, s.host.last6.2.1, s.host.last6.2.2, s.host.last6_until)) =
          ok (l6.1, l6.2.1, l6.2.2, s.host.last6_until) ∧
        ∀ src' dst' nh', l6 = (src', dst', some nh') →
          e6.any (fun e => decide (e.address = src')) = true ∧
          hop6Of c.gateway6 e6 dst' = some nh' := by
    by_cases hne_l : ((s.host.last6.1 != src128) || (s.host.last6.2.1 != dst128)) = true
    · obtain ⟨o1, ho1, ho1v⟩ :=
        ok_of_spec (next_hop6_v6_spec mem s.host s6 hs6 hs6le hinv.defaults.2.2 src128 dst128)
      rw [hcfg, hs6eq] at ho1v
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
    · exact ⟨s.host.last6, by simp [hne_l], hinv.last6⟩
  refine ⟨last6_new, ?_, hlast6_inv⟩
  have hne6 : (s.host.routes6_len != 0#usize) = false := by rw [hinv.defaults.2.2]; rfl
  have hwrap6 : wrap6 mem s.host rq.tos rq.protocol (rq.hop_limit.getD c.hop_limit) sa da out =
      ok ({ s.host with last6 := last6_new }, out') := by
    have hw6_step : wrap6 mem s.host rq.tos rq.protocol (rq.hop_limit.getD c.hop_limit) sa da out =
        ((if ((s.host.last6.1 != src128) || (s.host.last6.2.1 != dst128)) = true then do
            let o1 ← Host.next_hop6_v6 mem s.host src128 dst128
            ok (src128, dst128, o1, s.host.last6_until)
          else ok (s.host.last6.1, s.host.last6.2.1, s.host.last6.2.2, s.host.last6_until)) >>=
          fun (i2, i3, o, i4) =>
            fictionet_proto_ip.ipv6.write out
              { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
                hop_limit := rq.hop_limit.getD c.hop_limit, source := src128, destination := dst128 } >>=
            fun (_, out1) => ok ({ s.host with last6 := (i2, i3, o), last6_until := i4 }, out1)) := by
      unfold wrap6
      simp only [lift, bind_ok, hr6_0, hne6, Bool.false_eq_true, ↓reduceIte]
      rcases s.host.last6 with ⟨a, b, c0⟩
      change ((if (a != src128) = true then
          Host.next_hop6_v6 mem s.host src128 dst128 >>= fun o2 => ok (src128, dst128, o2, s.host.last6_until)
        else if (b != dst128) = true then
          Host.next_hop6_v6 mem s.host src128 dst128 >>= fun o2 => ok (src128, dst128, o2, s.host.last6_until)
        else ok (a, b, c0, s.host.last6_until)) >>=
        fun (i2, i3, o1, i4) =>
          fictionet_proto_ip.ipv6.write out
            { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
              hop_limit := rq.hop_limit.getD c.hop_limit, source := src128, destination := dst128 } >>=
          fun (_, out1) => ok ({ s.host with last6 := (i2, i3, o1), last6_until := i4 }, out1)) = _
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
        fun (_, out1) => ok ({ s.host with last6 := (a, b, c0), last6_until := s.host.last6_until }, out1)) = _
    rw [hw, bind_tc_ok]
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
  cases hhl : rq.hop_limit with
  | none =>
    simp only [bind_ok, hsrc_eq, hdst_eq]
    have hhl_eq : s.host.config.hop_limit = c.hop_limit := by rw [hcfg]
    have hwrap6' : wrap6 mem s.host rq.tos rq.protocol c.hop_limit sa da out =
        ok ({ s.host with last6 := last6_new }, out') := by simpa [hhl] using hwrap6
    change ((if (s.host.routes6_len != 0#usize) = true then Host.set_now mem s.host now else ok s.host) >>=
      fun host1 => wrap6 mem host1 rq.tos rq.protocol s.host.config.hop_limit sa da out >>=
        fun (host2, out1) => ok ({ s with host := host2 }, out1)) = _
    rw [hne6]; simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
    rw [hhl_eq, hwrap6', bind_tc_ok]
  | some h =>
    simp only [bind_ok, hsrc_eq, hdst_eq]
    have hwrap6' : wrap6 mem s.host rq.tos rq.protocol h sa da out =
        ok ({ s.host with last6 := last6_new }, out') := by simpa [hhl] using hwrap6
    change ((if (s.host.routes6_len != 0#usize) = true then Host.set_now mem s.host now else ok s.host) >>=
      fun host1 => wrap6 mem host1 rq.tos rq.protocol h sa da out >>=
        fun (host2, out1) => ok ({ s with host := host2 }, out1)) = _
    rw [hne6]; simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
    rw [hwrap6', bind_tc_ok]

/-- Master specification for `Ip.header` and `Ip.wrap` (plus `send4Unsent` /
`send6Unsent` on `LocalNetwork` link refusal and `Never` refusals). -/
theorem header_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (hinv : IpInv mem c e4 e6 s q) (hok_rq : SendOk c e4 e6 rq) :
    ∃ o,
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header mem s rq = ok o ∧
      o ≠ .Later ∧
      (∀ hd, o = .Now hd →
        hd.len.val ≤ 1280 ∧ hd.least.val = 0 ∧
        (∀ (now : U64) (t : Nat) (out : Slice U8),
          out.length = hd.len.val + rq.payload.val →
          (∀ p ∈ q.sent4, p.1 ≤ t) →
          (rq.dont_fragment = false → ∀ p ∈ q.sent4, t < p.1 + (hostOf c e4 e6).mdl →
            p.2.header.identification.toNat ≠ s.host.identification.val) →
          ∃ s' out' e q',
            Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem s now rq out =
              ok (s', out') ∧
            out'.length = out.length ∧
            out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            Whole.Step (hostOf c e4 e6) ipChoices q e q' ∧
            (Whole.whole (hostOf c e4 e6) ipChoices).below e = [] ∧
            (Whole.whole (hostOf c e4 e6) ipChoices).above e =
              [.send (sendOf rq (wire (out.val.drop hd.len.val)))] ∧
            (Whole.whole (hostOf c e4 e6) ipChoices).up e = [] ∧
            (Whole.whole (hostOf c e4 e6) ipChoices).down e =
              [.frame ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩] ∧
            (Whole.whole (hostOf c e4 e6) ipChoices).time e = some t ∧
            IpInv mem c e4 e6 s' q' ∧
            s'.host.limit.last = s.host.limit.last ∧
            (∀ p ∈ q'.sent4, p.1 ≤ t)) ∧
        (∀ (t : Nat),
          ∃ e, Whole.Step (hostOf c e4 e6) ipChoices q e q ∧
            (Whole.whole (hostOf c e4 e6) ipChoices).below e = [.unsent .localNetwork] ∧
            (Whole.whole (hostOf c e4 e6) ipChoices).above e =
              [.send (sendOf rq (List.replicate rq.payload.val 0))] ∧
            (Whole.whole (hostOf c e4 e6) ipChoices).up e = [.refused .localNetwork] ∧
            (Whole.whole (hostOf c e4 e6) ipChoices).down e =
              [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val] ∧
            (Whole.whole (hostOf c e4 e6) ipChoices).time e = some t)) ∧
      (∀ f, o = .Never f → ∀ (t : Nat),
        ∃ e, Whole.Step (hostOf c e4 e6) ipChoices q e q ∧
          (Whole.whole (hostOf c e4 e6) ipChoices).below e = [] ∧
          (Whole.whole (hostOf c e4 e6) ipChoices).above e =
            [.send (sendOf rq (List.replicate rq.payload.val 0))] ∧
          (Whole.whole (hostOf c e4 e6) ipChoices).up e = [.refused (sendRefusalOf f)] ∧
          (Whole.whole (hostOf c e4 e6) ipChoices).down e = [] ∧
          (Whole.whole (hostOf c e4 e6) ipChoices).time e = some t) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := hinv.addr6
  have hcfg := hinv.cfgEq
  have hpmax := hinv.pmax
  -- Helper for IPv4 `Never Arguments`
  have mkNever4Arg : ∀ (hbad : ¬ ∃ dg, Ipv4Built (hostOf c e4 e6) 0
      (sendOf rq (List.replicate rq.payload.val 0)) dg),
      ∀ t, ∃ e, Whole.Step (hostOf c e4 e6) ipChoices q e q ∧
        (Whole.whole (hostOf c e4 e6) ipChoices).below e = [] ∧
        (Whole.whole (hostOf c e4 e6) ipChoices).above e =
          [.send (sendOf rq (List.replicate rq.payload.val 0))] ∧
        (Whole.whole (hostOf c e4 e6) ipChoices).up e = [.refused .arguments] ∧
        (Whole.whole (hostOf c e4 e6) ipChoices).down e = [] ∧
        (Whole.whole (hostOf c e4 e6) ipChoices).time e = some t := by
    intro hbad t
    refine ⟨.send4 t 0 (sendOf rq (List.replicate rq.payload.val 0)) .refused [] (.refused .arguments),
      ⟨(by intro h; cases h), q.paths, ⟨rfl, fun ⟨_, dg, _, hs, _⟩ => hbad ⟨dg, hs.1⟩⟩, rfl,
        Or.inl ⟨rfl, hbad⟩, by simpa using hinv.sent4Unique, by cases q; simp⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  -- Helper for IPv6 `Never Arguments`
  have mkNever6Arg : ∀ (hv6 : (sendOf rq (List.replicate rq.payload.val 0)).ipv6 = true)
      (hdf : rq.dont_fragment = false)
      (hbad : ¬ ∃ fr, Ipv6Built (hostOf c e4 e6) (sendOf rq (List.replicate rq.payload.val 0)) fr),
      ∀ t, ∃ e, Whole.Step (hostOf c e4 e6) ipChoices q e q ∧
        (Whole.whole (hostOf c e4 e6) ipChoices).below e = [] ∧
        (Whole.whole (hostOf c e4 e6) ipChoices).above e =
          [.send (sendOf rq (List.replicate rq.payload.val 0))] ∧
        (Whole.whole (hostOf c e4 e6) ipChoices).up e = [.refused .arguments] ∧
        (Whole.whole (hostOf c e4 e6) ipChoices).down e = [] ∧
        (Whole.whole (hostOf c e4 e6) ipChoices).time e = some t := by
    intro hv6 hdf hbad t
    refine ⟨.send6 t (sendOf rq (List.replicate rq.payload.val 0)) [] (.refused .arguments),
      ⟨hv6, (by intro h; cases h), Or.inr ⟨rfl, Or.inl ⟨rfl, hbad⟩⟩,
        (fun _ h => by simp [sendOf, hdf] at h), (fun _ _ _ hf => by cases hf),
        q.paths, q.sent6Frag, Or.inl ⟨rfl, rfl, rfl⟩, by cases q; simp⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  -- Split on destination family
  cases hdst_eq : rq.destination with
  | V4 da =>
    simp only [SendOk, hdst_eq] at hok_rq
    obtain ⟨hpay_max, hok4⟩ := hok_rq
    cases hsrc_eq : rq.source with
    | V6 sa =>
      have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
        unfold Host.header_for; simp [hdst_eq, hsrc_eq]
      refine ⟨.Never .Arguments, hhf, (by intro h; cases h), (fun _ h => by cases h), ?_⟩
      intro f hf
      injection hf with hf; subst hf
      exact mkNever4Arg (fun ⟨_, hb⟩ => by
        have hlen := hb.2.1
        change (addrOf rq.source).length = 4 at hlen
        rw [hsrc_eq] at hlen
        change (wire sa.val).length = 4 at hlen
        rw [wire_length] at hlen
        have hsl : sa.val.length = 16 := by simp
        omega)
    | V4 sa =>
      simp only [hsrc_eq] at hok4
      obtain ⟨hnll_s, hnll_d, hndb, hnet, hnot_all1⟩ := hok4
      set src32 := core.num.U32.from_be_bytes sa
      set dst32 := core.num.U32.from_be_bytes da
      let ttl : U8 := rq.hop_limit.getD c.hop_limit
      have httl_cases : (rq.hop_limit = none ∧ ttl = c.hop_limit) ∨ rq.hop_limit = some ttl := by
        cases hhl : rq.hop_limit with
        | none => left; exact ⟨rfl, by simp [ttl, hhl]⟩
        | some h => right; simp [ttl, hhl]
      have hhf_v4 : Host.header_for mem s.host rq =
          ((if ttl = 0#u8 then ok (.Never .Arguments)
           else do
             let i ← src32 >>> 24#i32
             if i = 0#u32 then
               if rq.initializing = true then do
                 let i1 ← dst32 >>> 24#i32
                 if (decide (i1 = 0#u32) || decide (i1 = 127#u32)) = true then ok (.Never .Arguments)
                 else do
                   let hop ← Host.route4 mem s.host dst32
                   match hop with
                   | none => ok (.Never .NoRoute)
                   | some next_hop =>
                     if rq.payload > 1260#u32 then ok (.Never .TooLarge)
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
                   let hop ← Host.route4 mem s.host dst32
                   match hop with
                   | none => ok (.Never .NoRoute)
                   | some next_hop =>
                     if rq.payload > 1260#u32 then ok (.Never .TooLarge)
                     else do
                       let i2 ← fictionet_interface_datagrams.length v4.HEADER
                       let i3 ← i2 + rq.payload
                       ok (.Now ⟨v4.HEADER, ⟨next_hop, i3, rq.tos⟩, 0#usize⟩)
               else ok (.Never .Arguments)) :
            Result (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
              fictionet_interface_datagrams.SendRefusal)) := by
        have hstep0 : Host.header_for mem s.host rq =
            ((if ttl = 0#u8 then ok (.Never .Arguments)
             else do
               let i ← src32 >>> 24#i32
               if i = 0#u32 then
                 if rq.initializing = true then do
                   let i1 ← dst32 >>> 24#i32
                   if (decide (i1 = 0#u32) || decide (i1 = 127#u32)) = true then ok (.Never .Arguments)
                   else
                     let (most, _) := s.host.payload_max
                     do
                     let hop ← Host.route4 mem s.host dst32
                     match hop with
                     | none => ok (.Never .NoRoute)
                     | some next_hop =>
                       if rq.payload > most then ok (.Never .TooLarge)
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
                   else
                     let (most, _) := s.host.payload_max
                     do
                     let hop ← Host.route4 mem s.host dst32
                     match hop with
                     | none => ok (.Never .NoRoute)
                     | some next_hop =>
                       if rq.payload > most then ok (.Never .TooLarge)
                       else do
                         let i2 ← fictionet_interface_datagrams.length v4.HEADER
                         let i3 ← i2 + rq.payload
                         ok (.Now ⟨v4.HEADER, ⟨next_hop, i3, rq.tos⟩, 0#usize⟩)
                 else ok (.Never .Arguments)) :
              Result (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
                fictionet_interface_datagrams.SendRefusal)) := by
          unfold Host.header_for
          rw [hdst_eq, hsrc_eq]; dsimp only
          rcases httl_cases with ⟨hnone, hteq⟩ | hsome
          · rw [hnone]; simp only [bind_ok, lift, hcfg, ← hteq]; rfl
          · rw [hsome]; simp only [bind_ok, lift]; rfl
        rw [hstep0, hpmax]; rfl
      by_cases httl0 : ttl = 0#u8
      · have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
          rw [hhf_v4]; simp only [httl0, ↓reduceIte]
        refine ⟨.Never .Arguments, hhf, (by intro h; cases h), (fun _ h => by cases h), ?_⟩
        intro f hf; injection hf with hf; subst hf
        exact mkNever4Arg (fun ⟨dg, hb⟩ => by
          have httl_v : dg.header.ttl.toNat = 0 := by
            have h1 : dg.header.ttl.toNat = (rq.hop_limit.map (·.val)).getD (hostOf c e4 e6).defaultTtl := by
              simpa [sendOf] using hb.2.2.2.2.2.2.2.1
            have h2 : (rq.hop_limit.map (·.val)).getD (hostOf c e4 e6).defaultTtl = ttl.val := by
              rcases httl_cases with ⟨hnone, hteq⟩ | hsome
              · rw [hnone, hteq]; rfl
              · rw [hsome]; rfl
            rw [h1, h2, httl0]; rfl
          exact hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 httl_v)
      · have httl_nz : ttl.val ≠ 0 := fun e => httl0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show src32 >>> 24#i32 ⦃ r => r.val = src32.val / 2 ^ 24 ⦄ by
          step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
        obtain ⟨d24, hd24, hd24v⟩ := ok_of_spec (show dst32 >>> 24#i32 ⦃ r => r.val = dst32.val / 2 ^ 24 ⦄ by
          step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
        -- Evaluate the source-check branch cleanly:
        have hholds4 : Host.holds4 mem s.host src32 = ok (e4.any (fun e => e.address == src32)) := by
          obtain ⟨r, hr, hrv⟩ := ok_of_spec (holds4_spec mem s.host s4 hs4 hs4le src32)
          rw [hs4eq] at hrv; rw [hr, hrv]
          congr 1; apply List.any_congr rfl; intro e; by_cases h : e.address = src32 <;> simp [h]
        -- Helper for the common post-source-check IPv4 body:
        have hbody4 :
            ((src32.val / 2 ^ 24 = 0 ∧ rq.initializing = true) ∨
             (src32.val / 2 ^ 24 ≠ 0 ∧ e4.any (fun e => e.address == src32) = true)) →
            ∃ o : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
                fictionet_interface_datagrams.SendRefusal,
              (do
                let i1 ← dst32 >>> 24#i32
                if (decide (i1 = 0#u32) || decide (i1 = 127#u32)) = true then ok (.Never .Arguments)
                else do
                  let hop ← Host.route4 mem s.host dst32
                  match hop with
                  | none => ok (.Never .NoRoute)
                  | some next_hop =>
                    if rq.payload > 1260#u32 then ok (.Never .TooLarge)
                    else do
                      let i2 ← fictionet_interface_datagrams.length v4.HEADER
                      let i3 ← i2 + rq.payload
                      ok (.Now ⟨v4.HEADER, ⟨next_hop, i3, rq.tos⟩, 0#usize⟩)) = ok o ∧
              o ≠ .Later ∧
              (∀ hd, o = .Now hd →
                hd.len.val ≤ 1280 ∧ hd.least.val = 0 ∧
                (∀ (now : U64) (t : Nat) (out : Slice U8),
                  out.length = hd.len.val + rq.payload.val →
                  (∀ p ∈ q.sent4, p.1 ≤ t) →
                  (rq.dont_fragment = false → ∀ p ∈ q.sent4, t < p.1 + (hostOf c e4 e6).mdl →
                    p.2.header.identification.toNat ≠ s.host.identification.val) →
                  ∃ s' out' e q',
                    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem s now rq out = ok (s', out') ∧
                    out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
                    Whole.Step (hostOf c e4 e6) ipChoices q e q' ∧
                    (Whole.whole (hostOf c e4 e6) ipChoices).below e = [] ∧
                    (Whole.whole (hostOf c e4 e6) ipChoices).above e = [.send (sendOf rq (wire (out.val.drop hd.len.val)))] ∧
                    (Whole.whole (hostOf c e4 e6) ipChoices).up e = [] ∧
                    (Whole.whole (hostOf c e4 e6) ipChoices).down e = [.frame ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩] ∧
                    (Whole.whole (hostOf c e4 e6) ipChoices).time e = some t ∧
                    IpInv mem c e4 e6 s' q' ∧ s'.host.limit.last = s.host.limit.last ∧ ∀ p ∈ q'.sent4, p.1 ≤ t) ∧
                (∀ t, ∃ e, Whole.Step (hostOf c e4 e6) ipChoices q e q ∧
                  (Whole.whole (hostOf c e4 e6) ipChoices).below e = [.unsent .localNetwork] ∧
                  (Whole.whole (hostOf c e4 e6) ipChoices).above e = [.send (sendOf rq (List.replicate rq.payload.val 0))] ∧
                  (Whole.whole (hostOf c e4 e6) ipChoices).up e = [.refused .localNetwork] ∧
                  (Whole.whole (hostOf c e4 e6) ipChoices).down e =
                    [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val] ∧
                  (Whole.whole (hostOf c e4 e6) ipChoices).time e = some t)) ∧
              (∀ f, o = .Never f → ∀ t,
                ∃ e, Whole.Step (hostOf c e4 e6) ipChoices q e q ∧
                  (Whole.whole (hostOf c e4 e6) ipChoices).below e = [] ∧
                  (Whole.whole (hostOf c e4 e6) ipChoices).above e = [.send (sendOf rq (List.replicate rq.payload.val 0))] ∧
                  (Whole.whole (hostOf c e4 e6) ipChoices).up e = [.refused (sendRefusalOf f)] ∧
                  (Whole.whole (hostOf c e4 e6) ipChoices).down e = [] ∧
                  (Whole.whole (hostOf c e4 e6) ipChoices).time e = some t) := by
          intro hsrc_ok
          by_cases hdst0 : dst32.val / 2 ^ 24 = 0
          · have heq0 : d24 = 0#u32 := UScalar.eq_of_val_eq (by rw [hd24v, hdst0]; rfl)
            refine ⟨.Never .Arguments, by rw [hd24]; simp only [bind_ok, heq0, decide_true, Bool.true_or, ↓reduceIte],
              (by intro h; cases h), (fun _ h => by cases h), ?_⟩
            intro f hf; injection hf with hf; subst hf
            exact mkNever4Arg (fun ⟨dg, hb⟩ => by
              have hdg_dst : dg.header.dst.toNat = dst32.val := by
                have h1 : dg.header.dst = addr4 (wire da.val) := by
                  simpa [sendOf, hdst_eq, addrOf] using hb.2.2.2.2.1
                rw [← u32_from_be_bytes_wire da, addr4_natBytes] at h1
                exact congrArg BitVec.toNat h1
              have hntn := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              unfold v4IsThisNetwork at hntn
              rw [hdg_dst] at hntn; exact hntn (by omega))
          · have hne0 : d24 ≠ 0#u32 := by intro h; exact hdst0 (by rw [← hd24v, h]; rfl)
            -- RFC 1122 3.2.1.3(g): `{127, <any>}` "MUST NOT appear outside a host", and
            -- `layers/ip` has no loopback interface, so a 127/8 destination is refused.
            by_cases hdst_lb : dst32.val / 2 ^ 24 = 127
            · have heq127 : d24 = 127#u32 := UScalar.eq_of_val_eq (by rw [hd24v, hdst_lb]; rfl)
              have h1270 : ¬ (127#u32 = 0#u32) := by decide
              refine ⟨.Never .Arguments, by
                  rw [hd24]; simp only [bind_ok, heq127, h1270, decide_false, decide_true,
                    Bool.false_or, ↓reduceIte],
                (by intro h; cases h), (fun _ h => by cases h), ?_⟩
              intro f hf; injection hf with hf; subst hf
              exact mkNever4Arg (fun ⟨dg, hb⟩ => by
                have hdg_dst : dg.header.dst.toNat = dst32.val := by
                  have h1 : dg.header.dst = addr4 (wire da.val) := by
                    simpa [sendOf, hdst_eq, addrOf] using hb.2.2.2.2.1
                  rw [← u32_from_be_bytes_wire da, addr4_natBytes] at h1
                  exact congrArg BitVec.toNat h1
                have hnlb := (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl).2
                unfold v4IsLoopback at hnlb
                rw [hdg_dst] at hnlb; exact hnlb (by omega))
            have hdst_nlb : dst32.val / 2 ^ 24 ≠ 127 := hdst_lb
            have hne127 : d24 ≠ 127#u32 := by intro h; exact hdst_nlb (by rw [← hd24v, h]; rfl)
            have hdst_nz_u32 : dst32 ≠ 0#u32 := by
              intro h; apply hdst0; rw [h]; rfl
            obtain ⟨hop, hroute, hhop_eq⟩ := ok_of_spec (route4_spec mem s.host s4 hs4 hs4le
              hinv.defaults.2.1 (by rw [hcfg, hs4eq]; exact hinv.last4) dst32)
            rw [hcfg, hs4eq] at hhop_eq
            have hfh4 := firstHop4_of_hop4 c e4 e6 q.paths hinv.paths src32 dst32 rq.tos.val
              hdst_nz_u32 hnll_s hnll_d hndb hnet hnot_all1
            cases hhop_case : hop4Of c.gateway4 e4 dst32 with
            | none =>
              rw [hhop_case] at hhop_eq hfh4
              simp only [Option.map_none] at hhop_eq
              subst hhop_eq
              refine ⟨.Never .NoRoute, by
                rw [hd24]; simp only [bind_ok, hne0, hne127, decide_false, Bool.or_self,
                  Bool.false_eq_true, ↓reduceIte]; rw [hroute]; simp only [bind_ok],
                (by intro h; cases h), (fun _ h => by cases h), ?_⟩
              intro f hf; injection hf with hf; subst hf
              intro t
              have hno : ¬ ∃ nh, FirstHop (hostOf c e4 e6) q.paths
                  (sendKey (sendOf rq (List.replicate rq.payload.val 0))) nh := by
                simpa [sendKey, sendOf, hsrc_eq, hdst_eq, addrOf, src32, dst32, ← u32_from_be_bytes_wire] using hfh4
              refine ⟨.send4 t 0 (sendOf rq (List.replicate rq.payload.val 0)) .refused [] (.refused .noRoute),
                ⟨(by intro h; cases h), q.paths, ⟨rfl, fun ⟨nh, _, _, hs, _⟩ => hno ⟨nh, hs.2.1⟩⟩, rfl,
                  Or.inr (Or.inl ⟨rfl, hno⟩), by simpa using hinv.sent4Unique, by cases q; simp⟩,
                rfl, rfl, rfl, rfl, rfl⟩
            | some nh =>
              rw [hhop_case] at hhop_eq hfh4
              simp only [Option.map_some] at hhop_eq
              subst hhop_eq
              obtain ⟨hfh_nh, paths', hcache', hpaths'⟩ := hfh4
              by_cases hbig : rq.payload > 1260#u32
              · have hgt : 1260 < rq.payload.val := by scalar_tac
                refine ⟨.Never .TooLarge, by
                  rw [hd24]; simp only [bind_ok, hne0, hne127, decide_false, Bool.or_self,
                    Bool.false_eq_true, ↓reduceIte]; rw [hroute]; simp only [bind_ok, hbig, ↓reduceIte],
                  (by intro h; cases h), (fun _ h => by cases h), ?_⟩
                intro f hf; injection hf with hf; subst hf
                intro t
                let buf := mkBuf 20 (List.replicate rq.payload.val 0) (by scalar_tac)
                obtain ⟨_, dg, _, _, _, _, _, _, _, _, _, _, hbuilt_buf⟩ :=
                  ipv4_built_of_write c e4 e6 hinv.cfgOk rq sa da buf 0#u16 0 hsrc_eq hdst_eq
                    (by rw [mkBuf_length, List.length_replicate]; omega)
                    (by rw [mkBuf_length, List.length_replicate]; omega)
                    httl_nz hsrc_ok hdst0 hdst_nlb
                have hdrop_buf : wire (buf.val.drop 20) = List.replicate rq.payload.val 0 := by
                  rw [wire_drop]; exact mkBuf_drop 20 _ _
                rw [hdrop_buf] at hbuilt_buf
                have hfh_key : FirstHop (hostOf c e4 e6) q.paths
                    (sendKey (sendOf rq (List.replicate rq.payload.val 0))) (natBytes 4 nh.val) := by
                  simpa [sendKey, sendOf, hsrc_eq, hdst_eq, addrOf, src32, dst32, ← u32_from_be_bytes_wire] using hfh_nh
                have hno_fit : ¬ ∃ nh' dg' st'',
                    Ipv4Sendable (hostOf c e4 e6) q.paths 0 (sendOf rq (List.replicate rq.payload.val 0))
                      nh' dg' st'' ∧
                    dg'.header.totalLength.toNat ≤
                      q.paths.sendLimit (hostOf c e4 e6) (sendKey (sendOf rq (List.replicate rq.payload.val 0))) := by
                  rintro ⟨_, dg', _, ⟨hbd', _⟩, hfit⟩
                  rw [sendLimit_hostOf c e4 e6 q.paths hinv.cfgOk] at hfit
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
                    dsimp only [sendOf] at hpay'; rw [hpay', List.length_replicate]
                  omega
                refine ⟨.send4 t 0 (sendOf rq (List.replicate rq.payload.val 0)) .refused [] (.refused .tooLarge),
                  ⟨(by intro h; cases h), q.paths, ⟨rfl, hno_fit⟩, rfl,
                    Or.inr (Or.inr ⟨rfl, ⟨dg, hbuilt_buf⟩, ⟨natBytes 4 nh.val, hfh_key⟩⟩),
                    by simpa using hinv.sent4Unique, by cases q; simp⟩,
                  rfl, rfl, rfl, rfl, rfl⟩
              · have hle_pay : rq.payload.val ≤ 1260 := by scalar_tac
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
                      let hop ← Host.route4 mem s.host dst32
                      match hop with
                      | none => ok (.Never .NoRoute)
                      | some next_hop =>
                        if rq.payload > 1260#u32 then ok (.Never .TooLarge)
                        else do
                          let i2 ← fictionet_interface_datagrams.length v4.HEADER
                          let i3 ← i2 + rq.payload
                          ok (.Now ⟨v4.HEADER, ⟨next_hop, i3, rq.tos⟩, 0#usize⟩)) =
                    (ok (.Now hd) : Result (fictionet_core.layer.Sending
                      (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal)) := by
                  rw [hd24]; simp only [hne0, hne127, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
                    bind_ok]
                  rw [hroute]; simp only [bind_ok, hbig, ↓reduceIte, hhdr4, hlu, hadd, hd]
                refine ⟨.Now hd, hres, (by intro h; cases h), ?_, (fun _ h => by cases h)⟩
                intro hd' heq; injection heq with heq; subst heq
                refine ⟨by simp [hd], rfl, ?_, ?_⟩
                · intro now t out hout_len hmono hfresh
                  have hout_val : out.length = 20 + rq.payload.val := by simpa [hd] using hout_len
                  have h20 : 20 ≤ out.length := by omega
                  have hle1280 : out.length ≤ 1280 := by omega
                  obtain ⟨out', dg, hw, hlen', hdrop', henc, htot, hid, htos, hdf, hmf, hfo, hbuilt⟩ :=
                    ipv4_built_of_write c e4 e6 hinv.cfgOk rq sa da out s.host.identification 0
                      hsrc_eq hdst_eq h20 (by omega) httl_nz hsrc_ok hdst0 hdst_nlb
                  -- Evaluate `last4` update via `cache_hop4` in `wrap`:
                  obtain ⟨host_new, hwrap, hhost_r4, hhost_r6, hhost_eq_fields, hlast_inv⟩ :=
                    wrap4_no_routes mem c e4 e6 s q rq sa da now out out' hinv hsrc_eq hdst_eq hw
                  let id' := core.num.U16.wrapping_add s.host.identification 1#u16
                  let s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb :=
                    { s with host := { host_new with identification := id' } }
                  let fr : StackBoundary.Frame :=
                    ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
                  have hnh_eq : addrOf hd.requested.next_hop = natBytes 4 nh.val := by
                    simp [hd, addrOf, u32_to_be_bytes_wire]
                  have hkey_eq : sendKey (sendOf rq (wire (out.val.drop 20))) =
                      ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ := by
                    simp [sendKey, sendOf, hsrc_eq, hdst_eq, addrOf, src32, dst32, ← u32_from_be_bytes_wire]
                  have hsendable : Ipv4Sendable (hostOf c e4 e6) q.paths 0
                      (sendOf rq (wire (out.val.drop 20))) (natBytes 4 nh.val) dg paths' :=
                    ⟨hbuilt, hkey_eq ▸ hfh_nh, hkey_eq ▸ hcache', fun h => by simp [hostOf] at h⟩
                  have hfit : dg.header.totalLength.toNat ≤
                      q.paths.sendLimit (hostOf c e4 e6) (sendKey (sendOf rq (wire (out.val.drop 20)))) := by
                    rw [sendLimit_hostOf c e4 e6 q.paths hinv.cfgOk, htot]; exact hle1280
                  have huniq' : Ipv4IdentificationUnique (hostOf c e4 e6).mdl (q.sent4 ++ [(t, dg)]) :=
                    id_unique_append _ t q.sent4 dg hinv.sent4Unique hmono
                      (fun hdf_f p hp hlt => by rw [hid]; exact hfresh (by rw [← hdf]; exact hdf_f) p hp hlt)
                      hmf hfo
                  let q' : Whole.State := { q with paths := paths', sent4 := q.sent4 ++ [(t, dg)] }
                  have hstep : Whole.Step (hostOf c e4 e6) ipChoices q
                      (.send4 t 0 (sendOf rq (wire (out.val.drop 20))) (.sent (natBytes 4 nh.val) [dg]) [fr] .sent) q' := by
                    refine ⟨(by intro h; cases h), paths', ⟨dg, hsendable, Or.inl ⟨hfit, rfl⟩⟩,
                      ⟨rfl, by simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, forall_eq]
                               exact ⟨hnh_eq, henc, by simp [fr, hostOf, hinv.cfgOk.1, hlen', hle1280],
                                 by simp [fr, hd, htos]⟩⟩,
                      rfl, huniq', rfl⟩
                  have hinv' : IpInv mem c e4 e6 s' q' :=
                    { memLaws := hinv.memLaws, cfgEq := hhost_eq_fields.1.trans hinv.cfgEq, cfgOk := hinv.cfgOk,
                      pmax := hhost_eq_fields.2.1.trans hinv.pmax,
                      addr4 := by
                        obtain ⟨s4', hs4', hle4', heq4'⟩ := hinv.addr4
                        exact ⟨s4', by simp only [s', hhost_eq_fields.2.2.1]; exact hs4',
                          by simp only [s', hhost_eq_fields.2.2.2.1]; exact hle4',
                          by simp only [s', hhost_eq_fields.2.2.2.1]; exact heq4'⟩,
                      addr6 := by
                        obtain ⟨s6', hs6', hle6', heq6'⟩ := hinv.addr6
                        exact ⟨s6', by simp only [s', hhost_eq_fields.2.2.2.2.1]; exact hs6',
                          by simp only [s', hhost_eq_fields.2.2.2.2.2.1]; exact hle6',
                          by simp only [s', hhost_eq_fields.2.2.2.2.2.1]; exact heq6'⟩,
                      last4 := hlast_inv,
                      last6 := by simp only [s', hhost_eq_fields.2.2.2.2.2.2.1]; exact hinv.last6,
                      noReasm := hinv.noReasm,
                      owed := by simp only [s', hhost_eq_fields.2.2.2.2.2.2.2.1]; exact hinv.owed,
                      icmpSize := by simp only [s', hhost_eq_fields.2.2.2.2.2.2.2.1]; exact hinv.icmpSize,
                      owedOk := hinv.owedOk,
                      limit := by simp only [s', hhost_eq_fields.2.2.2.2.2.2.2.2]; exact hinv.limit,
                      paths := hpaths', sent4Unique := huniq', noIpsec := hinv.noIpsec,
                      defaults := ⟨hinv.defaults.1, by simp only [s', hhost_r4]; exact hinv.defaults.2.1,
                        by simp only [s', hhost_r6]; exact hinv.defaults.2.2⟩ }
                  refine ⟨s', out', .send4 t 0 (sendOf rq (wire (out.val.drop 20))) (.sent (natBytes 4 nh.val) [dg]) [fr] .sent,
                    q', hwrap, hlen', hdrop', hstep, rfl, rfl, rfl, rfl, rfl, hinv',
                    by simp only [s', hhost_eq_fields.2.2.2.2.2.2.2.2], ?_⟩
                  intro p hp
                  simp only [q', List.mem_append, List.mem_singleton] at hp
                  rcases hp with hm | rfl
                  · exact hmono p hm
                  · exact le_refl t
                · intro t
                  let buf := mkBuf 20 (List.replicate rq.payload.val 0) (by scalar_tac)
                  obtain ⟨_, dg, _, _, _, _, htot, _, _, _, _, _, hbuilt_buf⟩ :=
                    ipv4_built_of_write c e4 e6 hinv.cfgOk rq sa da buf 0#u16 0 hsrc_eq hdst_eq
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
                    simp [sendKey, sendOf, hsrc_eq, hdst_eq, addrOf, src32, dst32, ← u32_from_be_bytes_wire]
                  have hby_eq : hd.requested.bytes.val = dg.header.totalLength.toNat := by
                    rw [htot, mkBuf_length, List.length_replicate]
                    simp [hd, bytes4]
                  refine ⟨.send4Unsent t 0 (sendOf rq (List.replicate rq.payload.val 0))
                      .localNetwork (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val,
                    ⟨rfl, rfl, rfl, by rw [hnh_eq, hkey_eq]; exact hfh_nh,
                      ⟨dg, hbuilt_buf, hby_eq, rfl⟩, rfl⟩,
                    rfl, rfl, rfl, rfl, rfl⟩
        -- Now dispatch on `src32 / 2^24 = 0` vs `≠ 0`:
        by_cases hs0 : src32.val / 2 ^ 24 = 0
        · have heq0 : s24 = 0#u32 := UScalar.eq_of_val_eq (by rw [hs24v, hs0]; rfl)
          by_cases hinit : rq.initializing = true
          · obtain ⟨o, ho, hrest⟩ := hbody4 (Or.inl ⟨hs0, hinit⟩)
            refine ⟨o, ?_, hrest⟩
            rw [hhf_v4]; simp only [httl0, ↓reduceIte, hs24, bind_ok, heq0, hinit]; exact ho
          · have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
              rw [hhf_v4]; simp only [httl0, ↓reduceIte, hs24, bind_ok, heq0, hinit, Bool.false_eq_true]
            refine ⟨.Never .Arguments, hhf, (by intro h; cases h), (fun _ h => by cases h), ?_⟩
            intro f hf; injection hf with hf; subst hf
            exact mkNever4Arg (fun ⟨dg, hb⟩ => by
              have hdg_src : dg.header.src.toNat = src32.val := by
                have h1 : dg.header.src = addr4 (wire sa.val) := by
                  simpa [sendOf, hsrc_eq, addrOf] using hb.2.2.2.1
                rw [← u32_from_be_bytes_wire sa, addr4_natBytes] at h1
                exact congrArg BitVec.toNat h1
              have htn : v4IsThisNetwork dg.header.src := by unfold v4IsThisNetwork; rw [hdg_src]; omega
              rcases hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, hnt, _⟩ | ⟨hi, _⟩
              · exact hnt htn
              · exact hinit hi)
        · have hne0 : s24 ≠ 0#u32 := by intro h; exact hs0 (by rw [← hs24v, h]; rfl)
          by_cases hheld : e4.any (fun e => e.address == src32) = true
          · obtain ⟨o, ho, hrest⟩ := hbody4 (Or.inr ⟨hs0, hheld⟩)
            refine ⟨o, ?_, hrest⟩
            rw [hhf_v4]; simp only [httl0, ↓reduceIte, hs24, bind_ok, hne0, hholds4, hheld]; exact ho
          · have hheld_f : e4.any (fun e => e.address == src32) = false :=
              Bool.eq_false_iff.mpr hheld
            have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
              rw [hhf_v4]; simp only [httl0, ↓reduceIte, hs24, bind_ok, hne0, hholds4, hheld_f, Bool.false_eq_true]
            refine ⟨.Never .Arguments, hhf, (by intro h; cases h), (fun _ h => by cases h), ?_⟩
            intro f hf; injection hf with hf; subst hf
            exact mkNever4Arg (fun ⟨dg, hb⟩ => by
              have hdg_src : dg.header.src.toNat = src32.val := by
                have h1 : dg.header.src = addr4 (wire sa.val) := by
                  simpa [sendOf, hsrc_eq, addrOf] using hb.2.2.2.1
                rw [← u32_from_be_bytes_wire sa, addr4_natBytes] at h1
                exact congrArg BitVec.toNat h1
              rcases hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨hown, _⟩ | ⟨_, htn⟩
              · simp only [hostAddresses, hostOf, hdg_src, List.any_eq_true, beq_iff_eq] at hown
                obtain ⟨e, he, heq⟩ := hown
                have hval_eq := natBytes4_inj src32.val e.address.val (u32_lt _) (u32_lt _) heq
                apply hheld
                simp only [List.any_eq_true, beq_iff_eq]
                exact ⟨e, he, UScalar.eq_of_val_eq hval_eq.symm⟩
              · unfold v4IsThisNetwork at htn; rw [hdg_src] at htn; omega)
  | V6 da =>
    simp only [SendOk, hdst_eq] at hok_rq
    obtain ⟨hpay_max, hp46, hs_held_or0, hdf_ok⟩ := hok_rq
    set dst128 := core.num.U128.from_be_bytes da
    have hv6_send : (sendOf rq (List.replicate rq.payload.val 0)).ipv6 = true := by
      simp [sendOf, hdst_eq]
    cases hsrc_eq : rq.source with
    | V4 sa =>
      have hdf_f : rq.dont_fragment = false := by
        cases h : rq.dont_fragment
        · rfl
        · obtain ⟨_, hcontra, _⟩ := hdf_ok h; rw [hsrc_eq] at hcontra; cases hcontra
      have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
        unfold Host.header_for Host.hop6_for
        rw [hdst_eq]; dsimp only; simp only [lift, bind_ok]
        rw [hsrc_eq]; simp only [bind_ok]
      refine ⟨.Never .Arguments, hhf, (by intro h; cases h), (fun _ h => by cases h), ?_⟩
      intro f hf; injection hf with hf; subst hf
      exact mkNever6Arg hv6_send hdf_f (fun ⟨_, hb⟩ => by
        have hlen := hb.2.1
        change (addrOf rq.source).length = 16 at hlen
        rw [hsrc_eq] at hlen
        change (wire sa.val).length = 16 at hlen
        rw [wire_length] at hlen
        have hsl : sa.val.length = 4 := by simp
        omega)
    | V6 sa =>
      simp only [hsrc_eq] at hs_held_or0
      set src128 := core.num.U128.from_be_bytes sa
      by_cases hbadp : rq.protocol.val = 0 ∨ rq.protocol.val = 43 ∨ rq.protocol.val = 44 ∨
          rq.protocol.val = 50 ∨ rq.protocol.val = 51 ∨ rq.protocol.val = 59 ∨ rq.protocol.val = 60
      · have hdf_f : rq.dont_fragment = false := by
          cases h : rq.dont_fragment
          · rfl
          · obtain ⟨_, _, h0, h43, h44, h50, h51, h59, h60, _⟩ := hdf_ok h
            rcases hbadp with e | e | e | e | e | e | e <;> contradiction
        have hhop6_err : Host.hop6_for mem s.host { rq with destination := .V6 da, options := () } dst128 =
            ok (.Err (.Never .Arguments)) := by
          unfold Host.hop6_for
          dsimp only; rw [hsrc_eq]; dsimp only
          rcases hbadp with e | e | e | e | e | e | e
          · have he : rq.protocol = (0#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [e]; rfl); rw [he]; simp only [bind_ok, ↓reduceIte]
          · have he : rq.protocol = (43#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [e]; rfl); rw [he]; simp only [bind_ok, ↓reduceIte]
          · have he : rq.protocol = (44#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [e]; rfl); rw [he]; simp only [bind_ok, ↓reduceIte]
          · have he : rq.protocol = (50#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [e]; rfl); rw [he]; simp only [bind_ok, ↓reduceIte]
          · have he : rq.protocol = (51#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [e]; rfl); rw [he]; simp only [bind_ok, ↓reduceIte]
          · have he : rq.protocol = (59#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [e]; rfl); rw [he]; simp only [bind_ok, ↓reduceIte]
          · have he : rq.protocol = (60#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [e]; rfl); rw [he]; simp only [bind_ok, ↓reduceIte]
        have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
          unfold Host.header_for
          rw [hdst_eq]; dsimp only; simp only [lift, bind_ok]
          rw [hhop6_err]; simp only [bind_ok]
        refine ⟨.Never .Arguments, hhf, (by intro h; cases h), (fun _ h => by cases h), ?_⟩
        intro f hf; injection hf with hf; subst hf
        exact mkNever6Arg hv6_send hdf_f (fun ⟨fr, hb⟩ => by
          obtain ⟨pk, off, henc, _, htail, _⟩ := hb.2.2.2.2
          have hne := (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc htail).2
          rcases hbadp with e | e | e | e | e | e | e <;> simp_all)
      · push Not at hbadp
        obtain ⟨hp0, hp43, hp44, hp50, hp51, hp59, hp60⟩ := hbadp
        have hne0p : rq.protocol ≠ 0#u8 := fun e => hp0 (by rw [e]; rfl)
        have hne43p : rq.protocol ≠ 43#u8 := fun e => hp43 (by rw [e]; rfl)
        have hne44p : rq.protocol ≠ 44#u8 := fun e => hp44 (by rw [e]; rfl)
        have hne46p : rq.protocol ≠ 46#u8 := fun e => hp46 (by rw [e]; rfl)
        have hne50p : rq.protocol ≠ 50#u8 := fun e => hp50 (by rw [e]; rfl)
        have hne51p : rq.protocol ≠ 51#u8 := fun e => hp51 (by rw [e]; rfl)
        have hne59p : rq.protocol ≠ 59#u8 := fun e => hp59 (by rw [e]; rfl)
        have hne60p : rq.protocol ≠ 60#u8 := fun e => hp60 (by rw [e]; rfl)
        -- Shift helpers for dst and src:
        have hsr112 : dst128 >>> 112#i32 ⦃ r => r.val = dst128.val / 2 ^ 112 ⦄ := by
          step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow]
        obtain ⟨d112, hd112, hd112v⟩ := ok_of_spec hsr112
        have hsr120d : dst128 >>> 120#i32 ⦃ r => r.val = dst128.val / 2 ^ 120 ⦄ := by
          step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow]
        obtain ⟨d120, hd120, hd120v⟩ := ok_of_spec hsr120d
        have hsr120s : src128 >>> 120#i32 ⦃ r => r.val = src128.val / 2 ^ 120 ⦄ := by
          step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow]
        obtain ⟨s120, hs120, hs120v⟩ := ok_of_spec hsr120s
        let scope : U8 := UScalar.cast .U8 d112 &&& 15#u8
        have hscope_val : scope.val = (dst128.val / 2 ^ 112) % 16 := by
          simp only [scope, UScalar.val_and, UScalar.cast_val_eq, hd112v]
          have h15 : (15#u8 : U8).val = 2 ^ 4 - 1 := rfl
          rw [h15, Nat.and_two_pow_sub_one_eq_mod]
          change (dst128.val / 2 ^ 112 % 256) % 16 = _
          omega
        -- Step `Host.hop6_for` past the protocol check:
        have hhop6_step :
            Host.hop6_for mem s.host { rq with destination := .V6 da, options := () } dst128 =
            ((if ((dst128 = 0#u128 || dst128 = 1#u128) || (d120 = 255#u128 && scope = 0#u8)) = true then
              ok (.Err (.Never .Arguments))
             else if (src128 = 1#u128 || s120 = 255#u128) = true then
              ok (.Err (.Never .Arguments))
             else if src128 = 0#u128 then
              if rq.initializing = true then do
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
          unfold Host.hop6_for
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
              rw [hs120]; simp only [bind_ok]; rfl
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
        · have hdf_f : rq.dont_fragment = false := by
            cases h : rq.dont_fragment
            · rfl
            · obtain ⟨s', hs', _, _, _, _, _, _, _, h0, h1, hmc, _⟩ := hdf_ok h
              rw [hsrc_eq] at hs'; injection hs' with hs'; subst hs'
              rcases hdbad with e | e | e
              · exact False.elim (h0 (UScalar.eq_of_val_eq e))
              · exact False.elim (h1 (UScalar.eq_of_val_eq e))
              · exact False.elim (hmc e)
          have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
            unfold Host.header_for
            rw [hdst_eq]; dsimp only; simp only [lift, bind_ok]
            rw [hhop6_step, hd_bad_iff.mpr hdbad]; simp only [↓reduceIte, bind_ok]
          refine ⟨.Never .Arguments, hhf, (by intro h; cases h), (fun _ h => by cases h), ?_⟩
          intro f hf; injection hf with hf; subst hf
          exact mkNever6Arg hv6_send hdf_f (fun ⟨_, hb⟩ => by
            obtain ⟨pk, _, _, hmay, _, _, _, _, hpkd, _⟩ := hb.2.2.2.2
            have hd_nat : pk.header.dst.toNat = dst128.val := by
              have h1 : pk.header.dst = addr6 (wire da.val) := by
                simpa [sendOf, hdst_eq, addrOf] using hpkd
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
          · have hdf_f : rq.dont_fragment = false := by
              cases h : rq.dont_fragment
              · rfl
              · obtain ⟨s', hs', _, _, _, _, _, _, _, _, _, _, h1, hmc, _⟩ := hdf_ok h
                rw [hsrc_eq] at hs'; injection hs' with hs'; subst hs'
                rcases hsbad with e | e
                · exact False.elim (h1 (UScalar.eq_of_val_eq e))
                · exact False.elim (hmc e)
            have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
              unfold Host.header_for
              rw [hdst_eq]; dsimp only; simp only [lift, bind_ok]
              rw [hhop6_step, hd_cond_f, hs_bad_iff.mpr hsbad]; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
            refine ⟨.Never .Arguments, hhf, (by intro h; cases h), (fun _ h => by cases h), ?_⟩
            intro f hf; injection hf with hf; subst hf
            exact mkNever6Arg hv6_send hdf_f (fun ⟨_, hb⟩ => by
              obtain ⟨pk, _, _, hmay, _, _, _, hpks, _⟩ := hb.2.2.2.2
              have hs_nat : pk.header.src.toNat = src128.val := by
                have h1 : pk.header.src = addr6 (wire sa.val) := by
                  simpa [sendOf, hsrc_eq, addrOf] using hpks
                rw [← u128_from_be_bytes_wire sa, addr6_natBytes] at h1
                exact congrArg BitVec.toNat h1
              rcases hsbad with e | e
              · exact (hmay.2.2.2.2 rfl).1 (by rw [hs_nat, e]; rfl)
              · have hnm := hmay.2.1; unfold v6IsMulticast at hnm; rw [hs_nat, e] at hnm; cases hnm)
          · have hs_cond_f : (src128 = 1#u128 || s120 = 255#u128) = false :=
              Bool.eq_false_iff.mpr (fun h => hsbad (hs_bad_iff.mp h))
            push Not at hsbad
            obtain ⟨hs1, hsmc⟩ := hsbad
            -- Check source = 0 without initializing:
            by_cases hs0_noinit : src128 = 0#u128 ∧ rq.initializing = false
            · have hdf_f : rq.dont_fragment = false := by
                cases h : rq.dont_fragment
                · rfl
                · obtain ⟨s', hs', _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ := hdf_ok h
                  rw [hsrc_eq] at hs'; injection hs' with hs'; subst hs'
                  have := hi hs0_noinit.1; rw [hs0_noinit.2] at this; cases this
              have hhf : Host.header_for mem s.host rq = ok (.Never .Arguments) := by
                unfold Host.header_for
                rw [hdst_eq]; dsimp only; simp only [lift, bind_ok]
                rw [hhop6_step, hd_cond_f, hs_cond_f, hs0_noinit.1, hs0_noinit.2]
                simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
              refine ⟨.Never .Arguments, hhf, (by intro h; cases h), (fun _ h => by cases h), ?_⟩
              intro f hf; injection hf with hf; subst hf
              exact mkNever6Arg hv6_send hdf_f (fun ⟨_, hb⟩ => by
                have hu := hb.2.2.2.1
                have hun : unspecified6 (wire sa.val) = true := by
                  rw [← u128_from_be_bytes_wire sa, show core.num.U128.from_be_bytes sa = 0#u128 from hs0_noinit.1]
                  decide
                have := hu (by simp [sendOf, hsrc_eq, addrOf, hun])
                simp [sendOf, hs0_noinit.2] at this)
            · -- Source is valid (`0` with `initializing = true`, or held in `e6`):
              have hs_ok : (src128.val = 0 ∧ rq.initializing = true) ∨
                  (src128.val ≠ 0 ∧ e6.any (fun e => e.address == src128) = true) := by
                rcases hs_held_or0 with hz | hheld
                · left
                  have hinit : rq.initializing = true := by
                    cases h : rq.initializing
                    · exact absurd ⟨hz, h⟩ hs0_noinit
                    · rfl
                  exact ⟨by rw [hz]; rfl, hinit⟩
                · by_cases hz : src128 = 0#u128
                  · left
                    have hinit : rq.initializing = true := by
                      cases h : rq.initializing
                      · exact absurd ⟨hz, h⟩ hs0_noinit
                      · rfl
                    exact ⟨by rw [hz]; rfl, hinit⟩
                  · right; exact ⟨fun e => hz (UScalar.eq_of_val_eq e), hheld⟩
              -- Evaluate `hop6_for` → `Ok (next_hop6 dst128)`:
              obtain ⟨hop, hnh6, hhop_eq⟩ := ok_of_spec (next_hop6_spec mem s.host s6 hs6 hs6le hinv.defaults.2.2 dst128)
              rw [hcfg, hs6eq] at hhop_eq
              have hhop6_ok : Host.hop6_for mem s.host { rq with destination := .V6 da, options := () } dst128 = ok (.Ok hop) := by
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
              have hfh6 := firstHop6_of_hop6 c e4 e6 q.paths hinv.paths (wire sa.val) dst128 rq.tos.val
              cases hhop_case : hop6Of c.gateway6 e6 dst128 with
              | none =>
                rw [hhop_case] at hhop_eq hfh6
                simp only [Option.map_none] at hhop_eq
                subst hhop_eq
                have hdf_f : rq.dont_fragment = false := by
                  cases h : rq.dont_fragment
                  · rfl
                  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsome⟩ := hdf_ok h
                    simp [hhop_case] at hsome
                have hhf : Host.header_for mem s.host rq = ok (.Never .NoRoute) := by
                  unfold Host.header_for
                  rw [hdst_eq]; dsimp only; simp only [lift, bind_ok]
                  rw [hhop6_ok]; simp only [bind_ok, hpmax]; rfl
                refine ⟨.Never .NoRoute, hhf, (by intro h; cases h), (fun _ h => by cases h), ?_⟩
                intro f hf; injection hf with hf; subst hf
                intro t
                have hno : ¬ ∃ nh, FirstHop (hostOf c e4 e6) q.paths
                    (sendKey (sendOf rq (List.replicate rq.payload.val 0))) nh := by
                  simpa [sendKey, sendOf, hsrc_eq, hdst_eq, addrOf, dst128, ← u128_from_be_bytes_wire] using hfh6
                refine ⟨.send6 t (sendOf rq (List.replicate rq.payload.val 0)) [] (.refused .noRoute),
                  ⟨hv6_send, (by intro h; cases h), Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, hno⟩)⟩,
                    (fun _ h => by simp [sendOf, hdf_f] at h), (fun _ _ _ hf => by cases hf),
                    q.paths, q.sent6Frag, Or.inl ⟨rfl, rfl, rfl⟩, by cases q; simp⟩,
                  rfl, rfl, rfl, rfl, rfl⟩
              | some nh =>
                rw [hhop_case] at hhop_eq hfh6
                simp only [Option.map_some] at hhop_eq
                subst hhop_eq
                obtain ⟨hfh_nh, paths', hcache', hpaths'⟩ := hfh6
                by_cases hbig : rq.payload > 1240#u32
                · have hgt : 1240 < rq.payload.val := by scalar_tac
                  have hhf : Host.header_for mem s.host rq = ok (.Never .TooLarge) := by
                    have hstep1 : Host.header_for mem s.host rq =
                        ((if rq.payload > 1240#u32 then ok (.Never .TooLarge)
                         else do
                           let i1 ← fictionet_interface_datagrams.length v6.HEADER
                           let i2 ← i1 + rq.payload
                           ok (.Now ⟨v6.HEADER, ⟨.V6 (core.num.U128.to_be_bytes nh), i2, rq.tos⟩, 0#usize⟩)) :
                          Result (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
                            fictionet_interface_datagrams.SendRefusal)) := by
                      unfold Host.header_for
                      rw [hdst_eq]; dsimp only; simp only [lift, bind_ok]
                      rw [hhop6_ok]; simp only [bind_ok, hpmax]; rfl
                    rw [hstep1]; simp only [hbig, ↓reduceIte]
                  refine ⟨.Never .TooLarge, hhf, (by intro h; cases h), (fun _ h => by cases h), ?_⟩
                  intro f hf; injection hf with hf; subst hf
                  intro t
                  let buf := mkBuf 40 (List.replicate rq.payload.val 0) (by scalar_tac)
                  obtain ⟨out', _, _, _, _, _, _, _, hbuilt_buf⟩ :=
                    ipv6_built_of_write c e4 e6 hinv.cfgOk rq sa da nh buf hsrc_eq hdst_eq
                      (by rw [mkBuf_length, List.length_replicate]; omega)
                      (by rw [mkBuf_length, List.length_replicate]; omega)
                      hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 (fun ⟨a, b⟩ => hdmc a b) hs1 hsmc hs_ok
                  have hdrop_buf : wire (buf.val.drop 40) = List.replicate rq.payload.val 0 := by
                    rw [wire_drop]; exact mkBuf_drop 40 _ _
                  rw [hdrop_buf] at hbuilt_buf
                  have hfh_key : FirstHop (hostOf c e4 e6) q.paths
                      (sendKey (sendOf rq (List.replicate rq.payload.val 0))) (natBytes 16 nh.val) := by
                    simpa [sendKey, sendOf, hsrc_eq, hdst_eq, addrOf, dst128, ← u128_from_be_bytes_wire] using hfh_nh
                  have htoo : ∀ fr, Ipv6Built (hostOf c e4 e6) (sendOf rq (List.replicate rq.payload.val 0)) fr →
                      min (hostOf c e4 e6).mtu6
                        (q.paths.sendLimit (hostOf c e4 e6) (sendKey (sendOf rq (List.replicate rq.payload.val 0)))) <
                        fr.bytes.length := by
                    intro fr hbf
                    rw [sendLimit_hostOf c e4 e6 q.paths hinv.cfgOk]
                    simp only [hostOf, hinv.cfgOk.1, min_self]
                    obtain ⟨pk, off, henc', _, htail', _, _, _, _, _, _, hbody', _⟩ := hbf.2.2.2.2
                    have hmean := henc'.2.2.1
                    have hbl := henc'.2.1
                    have hbody_len : pk.body.length = rq.payload.val := by
                      rw [hbody']; change (List.replicate rq.payload.val 0).length = _; exact List.length_replicate
                    -- `pk.body = slice fr.bytes off (40 + v6PacketPayloadLength fr.bytes - off)` with `off ≥ 40`
                    have hoff_ge : 40 ≤ off :=
                      (ipv6_encodes_tail_props _ pk fr.bytes rq.protocol.val off henc' htail').1
                    have hbody_le : pk.body.length ≤ fr.bytes.length - off := by
                      unfold ipv6Meaning at hmean
                      have hcond : fr.bytes.length ≥ 40 ∧ fr.bytes.length ≥ 40 + v6PacketPayloadLength fr.bytes ∧
                          v6Version fr.bytes = 6 := by
                        by_contra hc; simp [hc] at hmean
                      simp only [hcond, and_self, ↓reduceIte] at hmean
                      cases hw' : (ipv6Walk (protocolConfig6 (hostOf c e4 e6)) fr.bytes).result with
                      | error e => simp [hw'] at hmean
                      | ok t' =>
                        simp only [hw', Option.some.injEq] at hmean
                        have ht' : t' = .upper rq.protocol.val off :=
                          (congrArg Ipv6Packet.tail hmean).trans htail'
                        subst ht'
                        have hbeq : pk.body = slice fr.bytes off (40 + v6PacketPayloadLength fr.bytes - off) :=
                          (congrArg Ipv6Packet.body hmean).symm
                        rw [hbeq]; simp [slice, hbl]
                    omega
                  refine ⟨.send6 t (sendOf rq (List.replicate rq.payload.val 0)) [] (.refused .tooLarge),
                    ⟨hv6_send, (by intro h; cases h),
                      Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, ⟨_, hbuilt_buf⟩, ⟨natBytes 16 nh.val, hfh_key⟩, htoo⟩))⟩,
                      (fun _ _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), (fun _ _ _ hf => by cases hf),
                      q.paths, q.sent6Frag, Or.inl ⟨rfl, rfl, rfl⟩, by cases q; simp⟩,
                    rfl, rfl, rfl, rfl, rfl⟩
                · have hle_pay : rq.payload.val ≤ 1240 := by scalar_tac
                  have hhdr6 : v6.HEADER = 40#usize := by
                    unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl
                  obtain ⟨hlu, hluv⟩ := length_u32_ok 40#usize (by scalar_tac)
                  let bytes6 : U32 := UScalar.ofNat (40 + rq.payload.val) (by change 40 + rq.payload.val ≤ 4294967295; omega)
                  have hadd : (UScalar.cast .U32 40#usize : U32) + rq.payload = ok bytes6 := by
                    have h : (UScalar.cast .U32 40#usize : U32) + rq.payload ⦃ x => x.val = 40 + rq.payload.val ⦄ := by
                      step as ⟨x, hx⟩; rw [hx, hluv]; rfl
                    obtain ⟨x, hx, hxv⟩ := ok_of_spec h
                    rw [hx]; congr 1; exact UScalar.eq_of_val_eq hxv
                  let hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32) :=
                    ⟨40#usize, ⟨.V6 (core.num.U128.to_be_bytes nh), bytes6, rq.tos⟩, 0#usize⟩
                  have hhf : Host.header_for mem s.host rq = ok (.Now hd) := by
                    have hstep1 : Host.header_for mem s.host rq =
                        ((if rq.payload > 1240#u32 then ok (.Never .TooLarge)
                         else do
                           let i1 ← fictionet_interface_datagrams.length v6.HEADER
                           let i2 ← i1 + rq.payload
                           ok (.Now ⟨v6.HEADER, ⟨.V6 (core.num.U128.to_be_bytes nh), i2, rq.tos⟩, 0#usize⟩)) :
                          Result (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
                            fictionet_interface_datagrams.SendRefusal)) := by
                      unfold Host.header_for
                      rw [hdst_eq]; dsimp only; simp only [lift, bind_ok]
                      rw [hhop6_ok]; simp only [bind_ok, hpmax]; rfl
                    rw [hstep1]; simp only [hbig, ↓reduceIte, hhdr6, hlu, hadd, bind_ok, hd]
                  refine ⟨.Now hd, hhf, (by intro h; cases h), ?_, (fun _ h => by cases h)⟩
                  intro hd' heq; injection heq with heq; subst heq
                  refine ⟨by simp [hd], rfl, ?_, ?_⟩
                  · intro now t out hout_len hmono _
                    have hout_val : out.length = 40 + rq.payload.val := by simpa [hd] using hout_len
                    have h40 : 40 ≤ out.length := by omega
                    have hle1280 : out.length ≤ 1280 := by omega
                    obtain ⟨out', hw, hlen', hdrop', hsrc6, hdst6, htc6, hnh6_w, hbuilt⟩ :=
                      ipv6_built_of_write c e4 e6 hinv.cfgOk rq sa da nh out hsrc_eq hdst_eq
                        h40 (by omega) hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 (fun ⟨a, b⟩ => hdmc a b) hs1 hsmc hs_ok
                    -- Evaluate `last6` update in `wrap6`:
                    obtain ⟨last6_new, hwrap, hlast6_inv⟩ :=
                      wrap6_no_routes mem c e4 e6 s q rq sa da now out out' hinv hsrc_eq hdst_eq hw
                    let s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb :=
                      { s with host := { s.host with last6 := last6_new } }
                    let fr : StackBoundary.Frame :=
                      ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
                    have hfr_eq : fr = ⟨natBytes 16 nh.val, wire out'.val, rq.tos.val⟩ := by
                      simp [fr, hd, addrOf, u128_to_be_bytes_wire]
                    have hkey_eq : (⟨true, source6 fr.bytes, destination6 fr.bytes, trafficClass6 fr.bytes⟩ : PathKey) =
                        ⟨true, wire sa.val, natBytes 16 dst128.val, rq.tos.val⟩ := by
                      simp [fr, hsrc6, hdst6, htc6, dst128, ← u128_from_be_bytes_wire]
                    have hhands : HandsLink6 (hostOf c e4 e6) q.paths t fr paths' := by
                      refine ⟨?_, ?_, ?_, ?_, ?_⟩
                      · rw [hkey_eq, hfr_eq]; exact hfh_nh
                      · rw [hkey_eq, hfr_eq]; exact hcache'
                      · left; rw [sendLimit_hostOf c e4 e6 q.paths hinv.cfgOk]; simp [fr, hlen', hle1280]
                      · simp [fr, hostOf, hinv.cfgOk.1, hlen', hle1280]
                      · simp [fr, hd, htc6]
                    have hnofrag : chainHasFragment (v6NextHeader fr.bytes) (v6Payload fr.bytes) = false := by
                      simp only [fr, hnh6_w]
                      exact chainHasFragment_nonext _ _ hp0 hp43 hp44 hp51 hp60
                    let q' : Whole.State :=
                      { q with paths := paths', sent6 := q.sent6 ++ [(source6 fr.bytes, destination6 fr.bytes)] }
                    have hstep : Whole.Step (hostOf c e4 e6) ipChoices q
                        (.send6 t (sendOf rq (wire (out.val.drop 40))) [fr] .sent) q' := by
                      refine ⟨by simp [sendOf, hdst_eq], (by intro h; cases h), Or.inl ⟨by simp, rfl⟩,
                        (fun _ _ => Or.inl ⟨rfl, by simp, fun x hx => by simp at hx; subst hx; exact hnofrag⟩),
                        (fun _ _ x hx => by simp at hx; subst hx; exact hnofrag),
                        paths', q.sent6Frag, Or.inr (Or.inl ⟨fr, rfl, by rw [hfr_eq]; exact hbuilt, hhands, rfl⟩), rfl⟩
                    have hinv' : IpInv mem c e4 e6 s' q' :=
                      { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
                        pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
                        last4 := hinv.last4, last6 := hlast6_inv, noReasm := hinv.noReasm, owed := hinv.owed,
                        icmpSize := hinv.icmpSize, owedOk := hinv.owedOk, limit := hinv.limit,
                        paths := hpaths', sent4Unique := hinv.sent4Unique,
                        noIpsec := hinv.noIpsec, defaults := hinv.defaults }
                    exact ⟨s', out', .send6 t (sendOf rq (wire (out.val.drop 40))) [fr] .sent, q',
                      hwrap, hlen', hdrop', hstep, rfl, rfl, rfl, rfl, rfl, hinv', rfl, hmono⟩
                  · intro t
                    have hbuf_max : 40 + (List.replicate rq.payload.val (0 : UInt8)).length ≤ Usize.max := by
                      rw [List.length_replicate]
                      have h65 : 65575 ≤ Usize.max := by
                        have : (65575#usize : Usize).val ≤ Usize.max := by scalar_tac
                        exact this
                      omega
                    let buf := mkBuf 40 (List.replicate rq.payload.val 0) hbuf_max
                    obtain ⟨out', _, hlen', _, _, _, _, _, hbuilt_buf⟩ :=
                      ipv6_built_of_write c e4 e6 hinv.cfgOk rq sa da nh buf hsrc_eq hdst_eq
                        (by rw [mkBuf_length, List.length_replicate]; omega)
                        (by rw [mkBuf_length, List.length_replicate]; omega)
                        hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 (fun ⟨a, b⟩ => hdmc a b) hs1 hsmc hs_ok
                    have hdrop_buf : wire (buf.val.drop 40) = List.replicate rq.payload.val 0 := by
                      rw [wire_drop]; exact mkBuf_drop 40 _ _
                    rw [hdrop_buf] at hbuilt_buf
                    have hnh_eq : addrOf hd.requested.next_hop = natBytes 16 nh.val := by
                      simp [hd, addrOf, u128_to_be_bytes_wire]
                    have hkey_eq : sendKey (sendOf rq (List.replicate rq.payload.val 0)) =
                        ⟨true, wire sa.val, natBytes 16 dst128.val, rq.tos.val⟩ := by
                      simp [sendKey, sendOf, hsrc_eq, hdst_eq, addrOf, dst128, ← u128_from_be_bytes_wire]
                    have hby_eq : hd.requested.bytes.val = (wire out'.val).length := by
                      rw [wire_length, show out'.val.length = out'.length from rfl, hlen', mkBuf_length,
                        List.length_replicate]
                      simp [hd, bytes6]
                    refine ⟨.send6Unsent t (sendOf rq (List.replicate rq.payload.val 0))
                        .localNetwork (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val,
                      ⟨hv6_send, rfl, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩,
                        fun _ _ => Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))),
                        by rw [hnh_eq, hkey_eq]; exact hfh_nh,
                        ⟨⟨natBytes 16 nh.val, wire out'.val, rq.tos.val⟩, hbuilt_buf, hby_eq, rfl⟩, rfl⟩,
                      rfl, rfl, rfl, rfl, rfl⟩

end IpLayerSend
