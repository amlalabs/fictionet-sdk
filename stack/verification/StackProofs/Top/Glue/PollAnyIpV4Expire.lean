import StackProofs.Top.Glue.PollAnyIpV4ArrivalHost
import StackProofs.Top.Glue.PollAnyIpNextHop4
import StackProofs.Top.Glue.PollNativeTimeExceeded4

/-! # The Time Exceeded about a fragment whose destination the host only takes in

The address is judged at the clock of the expiry. If the routes still give it, the error goes from it,
or from an address held if only that has a next hop, and the event is one of the wider host. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
  {g6 : List U128} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {s : StackDriven.IpState R MB} {q : Whole.State} {st : IpEvolvedState} {times : IpTimes}

/-- The first hop of a frame the stack sends for a datagram whose destination it takes in: from that
address, or from one it holds. -/
theorem takenFor4_firstHop (inv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) {p : List UInt8} {d from_ to_ next : U32} {tos : U8}
    (named : (takenFor4 s.host p).v4 = some d) (asked : to_ = wireSource4 p)
    (source : from_ = d ∨ IsLocal4 e4 from_)
    (found : (ipAdmissionView s.host).nextHop4 s.host.now from_ to_ tos = some next) :
    FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) (selectRoute4 r4 to_ s.host.now) none)
        (takenFor4 s.host p)) q.paths
      ⟨false, natBytes 4 from_.val, natBytes 4 to_.val, tos.val⟩ (natBytes 4 next.val) := by
  obtain ⟨_, config, held, listed⟩ := inv.reading
  obtain ⟨is, takes, free, _⟩ := takenFor4_named.2.2 d named
  have plain (from_ : U32) (hop : List UInt8) := firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed
    (e6 := e6) (g4 := g4) (g6 := g6) inv.paths inv.redirUsable noStale (selectRoute4 r4 to_ s.host.now)
    (fun none_ => by rw [none_]; rfl) from_ to_ tos hop
  have hop := (nextHop4_firstHop (view := ipAdmissionView s.host) (e6 := e6) (g4 := g4) (g6 := g6) (source := from_)
    (destination := to_) (tos := tos) (clock := s.host.now) (paths := q.paths) (hop := natBytes 4 next.val)
    (by
      rw [config, held, listed]
      exact (firstHop4_congr (cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) (selectRoute4 r4 to_ s.host.now) none)
        (cfg' := hostConfigWithStatic (hostOf { c with reassembly_timeout_ms := times.stored } e4 e6 g4 g6)
          (selectRoute4 r4 to_ s.host.now) none) rfl rfl rfl).trans (plain from_ _))).mpr ⟨next, found, rfl⟩
  rw [config, held, listed] at hop
  -- no first hop reads the reassembly timeout
  replace hop := (firstHop4_congr
    (cfg := hostConfigTaking (hostConfigWithStatic (hostOf { c with reassembly_timeout_ms := times.stored } e4 e6 g4 g6)
      (selectRoute4 r4 to_ s.host.now) none) ((ipAdmissionView s.host).takenFrom4 from_ to_))
    (cfg' := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6)
    (selectRoute4 r4 to_ s.host.now) none) ((ipAdmissionView s.host).takenFrom4 from_ to_)) rfl rfl rfl).mpr hop
  by_cases same : from_ = d
  · have whole : takenFor4 s.host p = (ipAdmissionView s.host).takenFrom4 from_ to_ := by
      rw [same, is, asked]
      unfold takenFor4 IpAdmissionView.arrivesFor4 at named ⊢
      split
      · rfl
      · rename_i closed; rw [ite_eq_right closed] at named; cases named
    rw [whole]; exact hop
  · have local_ := source.resolve_left same
    have holds : (ipAdmissionView s.host).holds4 from_ = true := by
      obtain ⟨cidr, inside, value⟩ := local_
      unfold IpAdmissionView.holds4
      rw [held, List.any_eq_true]
      exact ⟨cidr, inside, decide_eq_true (UScalar.eq_of_val_eq value)⟩
    have nothing : (ipAdmissionView s.host).takenFrom4 from_ to_ = {} := by
      unfold IpAdmissionView.takenFrom4; rw [holds]; simp
    rw [nothing, hostConfigTaking_none] at hop
    have other : (takenFor4 s.host p).names4 (natBytes 4 from_.val) = false := by
      rw [TakenAddress.names4, named]
      simp only [Option.any_some, beq_eq_false_iff_ne, ne_eq]
      exact fun equal => same (UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) equal))
    refine (firstHop4_congr (cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) (selectRoute4 r4 to_ s.host.now) none)
      (cfg' := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) (selectRoute4 r4 to_ s.host.now) none)
        (takenFor4 s.host p)) ?_ rfl rfl).mpr hop
    unfold direct4 connected4 sameNet4
    simp only [hostConfigTaking, other, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    try rfl

/-- The host for the expiry of `k` goes by the timeout that reassembly was opened under. -/
theorem hostConfigFor_expire {k : Key} {r : Reassembly} (entry : (k, r) ∈ st.q.reasm)
    (alone : ∀ r', (k, r') ∈ st.q.reasm → r' = r) (now : Nat) (owe : List StackBoundary.Frame) :
    st.hostConfigFor c₀ (.expireReasm4 now k owe) = { st.hostConfig c₀ with timeout4 := st.lifetime k r.first } := by
  have found : st.q.reasm.find? (fun open_ => decide (open_.1 = k)) = some (k, r) := by
    cases is : st.q.reasm.find? (fun open_ => decide (open_.1 = k)) with
    | none => exact absurd rfl (of_decide_eq_false (Bool.eq_false_iff.mpr (List.find?_eq_none.mp is _ entry)))
    | some other =>
      have key : other.1 = k := by
        have found := List.find?_some is; exact of_decide_eq_true found
      have inside := List.mem_of_find?_eq_some is
      obtain ⟨k', r'⟩ := other
      obtain rfl : k' = k := key
      rw [alone r' inside]
  unfold IpEvolvedState.hostConfigFor timedKey4
  simp only [Option.bind_some, found, Option.map_some]

/-- The expiry of `k` by its own timeout is one timed event, with what the host takes in for it. -/
theorem expire4_own_step {k : Key} {r : Reassembly} {now : U64} {owe : List StackBoundary.Frame} {address : TakenAddress}
    {router : Option U32} {q' : Whole.State}
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6) (entry : (k, r) ∈ st.q.reasm)
    (alone : ∀ r', (k, r') ∈ st.q.reasm → r' = r)
    (taking : st.Taking c₀ now address none)
    (selected : ∀ gw, router = some gw → ∃ dst, LongestPrefixRoute4 (st.routes4.map toSpecRoute4) dst now.val (some gw.bv))
    (step : Whole.Step (hostConfigTaking (hostConfigWithStatic
      { hostOf c e4 e6 g4 g6 with timeout4 := st.lifetime k r.first } router none) address) ipChoices st.q
      (.expireReasm4 now.val k owe) q') :
    IpNativeRoutedStep c₀ st (.timed (.own (.expireReasm4 now.val k owe) now address router none)) { st with q := q' } := by
  refine ⟨⟨k, rfl⟩, .inr rfl, taking, selected, (fun _ no => by cases no), q', ?_, rfl⟩
  rw [hostConfigFor_expire entry alone, host]
  exact step

/-- The reassembly `k`, open past its time with the fragment `z` in hand, whose destination `dstU` the
stack takes in at its clock: the Time Exceeded `f` is one step of the wider host, to its first hop. -/
theorem expire4_taken_step {k : Key} {r : Reassembly} {z : Zero} {dstU srcU from_ next : U32}
    {f : StackBoundary.Frame} {out : Ipv4Datagram} {quote : Slice U8}
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6) (anyIp : st.anyIp = c.any_ip)
    (addresses : st.addrs4 = e4) (routes : st.routes4 = r4)
    (inv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s st.q)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (named : (takenFor4 s.host z.invoking).v4 = some dstU)
    (addressed : Addressed4 (hostTaking4 c e4 e6 g4 g6 s.host z.invoking) z.invoking .unicast)
    (entry : (k, r) ∈ st.q.reasm) (key : ∃ a b p i, k = .v4 a b p i)
    (alone : ∀ r', (k, r') ∈ st.q.reasm → r' = r)
    (ended : r.first + st.lifetime k r.first ≤ s.host.now.val) (open_ : ¬ ∃ n z, Finished r n z)
    (zero : r.zero = some z) (live : r.abandoned = false)
    (trusted : V4HeaderTrusted z.invoking) (first : v4FragmentOffset z.invoking = 0) (more : v4MF z.invoking = true)
    (single : z.linkGroup = false) (kept : destination4 z.header = destination4 z.invoking)
    (sourceIs : source4 z.invoking = natBytes 4 srcU.val) (destinationIs : destination4 z.invoking = natBytes 4 dstU.val)
    (srcWord : BitVec.ofNat 32 (v4Src z.invoking) = srcU.bv) (dstWord : BitVec.ofNat 32 (v4Dst z.invoking) = dstU.bv)
    (named_ : srcU.val / 2 ^ 24 ≠ 0)
    (noError : v4Protocol z.invoking = 1 → z.invoking.length > v4HeaderLen z.invoking →
      icmp4IsErrorType (byteAt z.invoking (v4HeaderLen z.invoking)) = false)
    (quoted : wire quote.val = z.invoking.take (v4HeaderLen z.invoking + 8))
    (which : from_ = dstU ∨ IsLocal4 e4 from_)
    (found : (ipAdmissionView s.host).nextHop4 s.host.now from_ srcU 0#u8 = some next)
    (hop : f.nextHop = natBytes 4 next.val) (short : f.bytes.length ≤ c.mtu.val)
    (carries : Carries4 out f) (whole : Ipv4Whole out)
    (tos : out.header.tos.toNat = 0) (ttl : out.header.ttl.toNat = c.hop_limit.val)
    (icmp : out.header.protocol.toNat = 1) (from__ : out.header.src = from_.bv) (to_ : out.header.dst = srcU.bv)
    (payload : Icmp4Encodes (.timeExceeded 1 (wire quote.val)) out.payload) :
    IpNativeRoutedStep c₀ st (.timed (.own (.expireReasm4 s.host.now.val k [f]) s.host.now (takenFor4 s.host z.invoking)
        (selectRoute4 r4 srcU s.host.now) none))
      { st with q := { st.q with
          owed := st.q.owed ++ [f], reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ k))
          held := if st.q.held = some k then none else st.q.held } } ∧
    FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) (selectRoute4 r4 srcU s.host.now) none)
      (takenFor4 s.host z.invoking)) st.q.paths (Whole.key4 f.bytes) f.nextHop := by
  have long : 20 ≤ z.invoking.length := trusted.1
  have config1280 := inv.cfgOk.toConfigOkWithMtu1280
  have sourceOk : validSource4 (hostOf c e4 e6 g4 g6) (natBytes 4 srcU.val) = true := by
    have valid := Addressed4.valid_source addressed
    rw [sourceIs] at valid; exact valid
  have sourceFacts : srcU.val / 2 ^ 28 < 14 ∧ srcU.val / 2 ^ 24 ≠ 127 ∧
      srcU ≠ core.num.U32.MAX ∧ ¬ ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = srcU.val := by
    rw [validSource4_hostOf_iff] at sourceOk
    refine ⟨by omega, by omega, fun e => ?_, fun h => sourceOk (Or.inr (Or.inr h))⟩
    have value := congrArg UScalar.val e
    have top : core.num.U32.MAX.val = 4294967295 := by simp [core.num.U32.MAX, U32.rMax]
    rw [top] at value; exact sourceOk (Or.inl (by omega))
  have heldSingle {a : U32} (held : IsLocal4 e4 a) : SingleHost4 e4 a := by
    obtain ⟨narrow, low, notZero, notLoop⟩ := local4_facts _ e4 e6 g4 g6 config1280 a held
    exact ⟨narrow, low, notZero, notLoop⟩
  have takenSingle : SingleHost4 e4 dstU := by
    obtain ⟨narrow, low, notZero, notLoop⟩ := takenFor4_single inv named
    exact ⟨narrow, low, notZero, notLoop⟩
  let wide := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) (selectRoute4 r4 srcU s.host.now) none)
    (takenFor4 s.host z.invoking)
  have own : wide.local4 (natBytes 4 from_.val) = true := by
    show ((hostOf c e4 e6 g4 g6).local4 _ || (takenFor4 s.host z.invoking).names4 _) = true
    rcases which with rfl | held
    · rw [TakenAddress.names4, named]; simp
    · rw [(local4_hostOf_iff c e4 e6 g4 g6 from_).mpr held]; rfl
  have response := timeExceeded4_response (cfg := wide) (broadcast4_hostOf_iff c e4 e6 g4 g6)
    (broadcastTo4_hostOf_iff c e4 e6 g4 g6) own (which.elim (fun same => same ▸ takenSingle) heldSingle)
    takenSingle sourceFacts trusted first more single kept destinationIs srcWord dstWord named_ noError
    quoted carries.1 whole (by rw [ttl]; have := inv.cfgOk.hop_limit_pos; omega) icmp from__ to_ payload
  have fits : Carries4Reply (min wide.mtu4 (st.q.paths.sendLimit wide (key4Datagram out))) out [f] := by
    show Carries4Reply (min (hostOf c e4 e6 g4 g6).mtu4
      (st.q.paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram out))) out [f]
    left; refine ⟨f, rfl, carries, ?_⟩
    rw [sendLimit_hostOf]
    simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte,
      hostOf, RfcFormIpReading.ipHostOf, min_self]
    exact short
  constructor
  · refine expire4_own_step host entry alone
      (takenFor4_taking inv host anyIp addresses routes none (fun _ no => by cases no)) (fun gw chosen => ?_) ?_
    · have longest := selectRoute4_longest_prefix s.host.routes4.to_slice s.host.routes4_len srcU s.host.now
      have listed : s.host.routes4.to_slice.val.take s.host.routes4_len.val = st.routes4 := by
        rw [routes]; simpa [liveRoutes4] using inv.routes4Take
      rw [listed, routes, chosen] at longest
      exact ⟨srcU.bv, by rw [routes]; exact longest⟩
    · exact StepExpireReasm4Facts.step (ch := ipChoices) (r := r) {
        mem := entry, key_v4 := key
        timed_out := by
          rw [hostConfigTaking_timeout, hostConfigWithStatic_timeout]
          obtain ⟨_, _, _, _, rfl⟩ := key
          exact ended
        unfinished := open_
        reply := Or.inr ⟨by simp, z, out, _, zero, live, fits, response⟩
        state_eq := rfl }
  · have keyIs : Whole.key4 f.bytes = ⟨false, natBytes 4 from_.val, natBytes 4 srcU.val, (0#u8 : U8).val⟩ := by
      rw [key4_of_carries4 carries]; unfold Whole.key4Datagram
      rw [from__, to_, tos]; rfl
    rw [keyIs, hop]
    exact takenFor4_firstHop inv noStale named (UScalar.eq_of_val_eq (congrArg BitVec.toNat srcWord).symm) which found

#print axioms takenFor4_firstHop
#print axioms hostConfigFor_expire
#print axioms expire4_own_step
#print axioms expire4_taken_step

end StackGlue.Poll
