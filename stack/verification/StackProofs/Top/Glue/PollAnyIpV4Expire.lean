import StackProofs.Top.Glue.PollAnyIpV4ArrivalHost
import StackProofs.Top.Glue.PollAnyIpNextHop4
import StackProofs.Top.Glue.PollNativeTimeExceeded4
import IpLayer.Top.Runs.EndOwes4
import StackProofs.Top.Glue.ZeroNoErrorAbout4Facts
import StackProofs.Effect.CutEnds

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
  {s : StackDriven.IpState R MB} {q : Whole.State} {st : IpEvolvedState}

/-- The stack takes in for a datagram what the state of the relation does at its clock. -/
theorem takenFor4_state (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6) (anyIp : st.anyIp = c.any_ip)
    (addresses : st.addrs4 = e4) (routes : st.routes4 = r4) (p : List UInt8) :
    takenFor4 s.host p = st.takenFor4 s.host.now p := by
  obtain ⟨_, config, held, listed⟩ := inv.reading
  have loop : (ipAdmissionView s.host).config.loopback = st.q.loopback := by
    have reject := congrArg HostConfig.rejectOwnSource4 host
    change (!st.q.loopback) = (!c.loopback) at reject
    rw [config]; exact (Bool.not_inj reject).symm
  have holds (a : U32) : (ipAdmissionView s.host).holds4 a = st.holds4 a := by
    unfold IpAdmissionView.holds4 IpEvolvedState.holds4; rw [held, addresses]
  have takes (a : U32) : (ipAdmissionView s.host).takes4 a = st.takes4 s.host.now a :=
    (IpEvolvedState.takes4_view (st := st) (view := ipAdmissionView s.host) (by rw [config]; exact anyIp.symm)
      (held.trans addresses.symm) (listed.trans routes.symm) a).symm
  unfold takenFor4 IpAdmissionView.arrivesFor4 IpAdmissionView.takenFrom4 IpEvolvedState.takenFor4
  rw [loop, holds, holds, takes, held, addresses]

/-- The first hop of a frame the stack sends for a datagram whose destination it takes in: from that
address, or from one it holds. -/
theorem takenFor4_firstHop (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) {p : List UInt8} {d from_ to_ : U32} {tos : U8}
    {hop : List UInt8}
    (named : (takenFor4 s.host p).v4 = some d) (asked : to_ = wireSource4 p)
    (source : from_ = d ∨ IsLocal4 e4 from_) :
    FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) (selectRoute4 r4 to_ s.host.now) none)
        (takenFor4 s.host p)) q.paths
      ⟨false, natBytes 4 from_.val, natBytes 4 to_.val, tos.val⟩ hop ↔
    ∃ next, (ipAdmissionView s.host).nextHop4 s.host.now from_ to_ tos = some next ∧ hop = natBytes 4 next.val := by
  obtain ⟨_, config, held, listed⟩ := inv.reading
  obtain ⟨is, takes, free, _⟩ := takenFor4_named.2.2 d named
  have plain (from_ : U32) (hop : List UInt8) := firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed
    (e6 := e6) (g4 := g4) (g6 := g6) inv.paths inv.redirUsable noStale (selectRoute4 r4 to_ s.host.now)
    (fun none_ => by rw [none_]; rfl) from_ to_ tos hop
  have first := (nextHop4_firstHop (view := ipAdmissionView s.host) (e6 := e6) (g4 := g4) (g6 := g6) (source := from_)
    (destination := to_) (tos := tos) (clock := s.host.now) (paths := q.paths) (hop := hop)
    (by
      rw [config, held, listed]
      exact (firstHop4_congr (cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) (selectRoute4 r4 to_ s.host.now) none)
        (cfg' := hostConfigWithStatic (hostOf c e4 e6 g4 g6)
          (selectRoute4 r4 to_ s.host.now) none) rfl rfl rfl).trans (plain from_ _)))
  rw [config, held, listed] at first
  -- no first hop reads the reassembly timeout
  replace first := (firstHop4_congr
    (cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6)
      (selectRoute4 r4 to_ s.host.now) none) ((ipAdmissionView s.host).takenFrom4 from_ to_))
    (cfg' := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6)
    (selectRoute4 r4 to_ s.host.now) none) ((ipAdmissionView s.host).takenFrom4 from_ to_)) rfl rfl rfl).trans first
  by_cases same : from_ = d
  · have whole : takenFor4 s.host p = (ipAdmissionView s.host).takenFrom4 from_ to_ := by
      rw [same, is, asked]
      unfold takenFor4 IpAdmissionView.arrivesFor4 at named ⊢
      split
      · rfl
      · rename_i closed; rw [ite_eq_right closed] at named; cases named
    rw [whole]; exact first
  · have local_ := source.resolve_left same
    have holds : (ipAdmissionView s.host).holds4 from_ = true := by
      obtain ⟨cidr, inside, value⟩ := local_
      unfold IpAdmissionView.holds4
      rw [held, List.any_eq_true]
      exact ⟨cidr, inside, decide_eq_true (UScalar.eq_of_val_eq value)⟩
    have nothing : (ipAdmissionView s.host).takenFrom4 from_ to_ = {} := by
      unfold IpAdmissionView.takenFrom4; rw [holds]; simp
    rw [nothing, hostConfigTaking_none] at first
    have other : (takenFor4 s.host p).names4 (natBytes 4 from_.val) = false := by
      rw [TakenAddress.names4, named]
      simp only [Option.any_some, beq_eq_false_iff_ne, ne_eq]
      exact fun equal => same (UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) equal))
    refine (firstHop4_congr (cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) (selectRoute4 r4 to_ s.host.now) none)
      (cfg' := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) (selectRoute4 r4 to_ s.host.now) none)
        (takenFor4 s.host p)) ?_ rfl rfl).trans first
    unfold direct4 connected4 sameNet4
    simp only [hostConfigTaking, other, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    try rfl

/-- Every frame of a reply carries a datagram from the reply's source to its destination. -/
theorem carried_of_carries4Reply {limit : Nat} {out : Ipv4Datagram} {frames : List StackBoundary.Frame}
    (carries : Carries4Reply limit out frames) {f : StackBoundary.Frame} (inside : f ∈ frames) :
    ∃ d, Carries4 d f ∧ d.header.src = out.header.src ∧ d.header.dst = out.header.dst := by
  rcases carries with ⟨_, rfl, carried, _⟩ | ⟨_, pieces, fragments, length, each⟩
  · simp only [List.mem_singleton] at inside; subst inside; exact ⟨out, carried, rfl, rfl⟩
  · obtain ⟨j, low, rfl⟩ := List.getElem_of_mem inside
    have low' : j < pieces.length := by omega
    have pair : (pieces[j]'low', frames[j]'low) ∈ pieces.zip frames := by
      have both : j < (pieces.zip frames).length := by simp [List.length_zip, length]; omega
      rw [← List.getElem_zip (l := pieces) (l' := frames) (i := j) (h := both)]
      exact List.getElem_mem both
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, src, dst, _⟩ :=
      fragments.2.2.2.2.2 j (pieces[j]'low') (List.getElem?_eq_getElem low')
    exact ⟨pieces[j]'low', (each _ pair).1, src, dst⟩

/-- Every frame of a reply goes from the reply's source to its destination. -/
theorem key4_of_carries4Reply {limit : Nat} {out : Ipv4Datagram} {frames : List StackBoundary.Frame}
    (carries : Carries4Reply limit out frames) {f : StackBoundary.Frame} (inside : f ∈ frames) (tos : f.tos = 0) :
    Whole.key4 f.bytes = ⟨false, natBytes 4 out.header.src.toNat, natBytes 4 out.header.dst.toNat, 0⟩ := by
  obtain ⟨d, carried, src, dst⟩ := carried_of_carries4Reply carries inside
  rw [key4_of_carries4 carried]; unfold Whole.key4Datagram
  rw [src, dst, show d.header.tos.toNat = 0 by rw [← carried.2, tos]]

/-- Where the stack has no next hop, neither from the address it takes in nor from one it holds, no
error about the datagram is valid. -/
theorem taken_no_expire4_reply (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) {z : Zero} {dstU srcU : U32}
    (named : (takenFor4 s.host z.invoking).v4 = some dstU) (sourceIs : srcU = wireSource4 z.invoking)
    (none_ : ∀ from_, from_ = dstU ∨ (ipAdmissionView s.host).holds4 from_ = true →
      (ipAdmissionView s.host).nextHop4 s.host.now from_ srcU 0#u8 = none) :
    ¬ ∃ fs, TakenExpire4ReplyOk c₀ (hostOf c e4 e6 g4 g6) q.paths (takenFor4 s.host z.invoking)
      (selectRoute4 r4 srcU s.host.now) z fs := by
  rintro ⟨fs, some_, _, out, part, x, response, cut, carries, each⟩
  obtain ⟨f, inside⟩ := List.exists_mem_of_ne_nil fs some_
  obtain ⟨_, tos, first⟩ := each f inside
  let from_ : U32 := ⟨out.header.src⟩
  have own : ((hostOf c e4 e6 g4 g6).local4 (natBytes 4 from_.val) ||
      (takenFor4 s.host z.invoking).names4 (natBytes 4 from_.val)) = true := response.fields.src_own
  have which : from_ = dstU ∨ IsLocal4 e4 from_ := by
    rcases Bool.or_eq_true_iff.mp own with held | taken
    · exact .inr ((local4_hostOf_iff c e4 e6 g4 g6 from_).mp held)
    · rw [TakenAddress.names4, named] at taken
      simp only [Option.any_some, beq_iff_eq] at taken
      exact .inl (UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) taken))
  have to_ : out.header.dst.toNat = srcU.val := by
    rw [response.fields.dst_eq, sourceIs]; rfl
  rw [key4_of_carries4Reply carries inside tos, (StackEffect.ends_of_cut cut).1, (StackEffect.ends_of_cut cut).2, to_] at first
  obtain ⟨next, found, _⟩ := (takenFor4_firstHop (tos := 0#u8) (from_ := from_) inv noStale named sourceIs which).mp first
  rw [none_ from_ (which.imp id fun held => ?_)] at found
  · cases found
  · obtain ⟨cidr, at_, value⟩ := held
    rw [IpAdmissionView.holds4, inv.reading.2.2.1, List.any_eq_true]
    exact ⟨cidr, at_, decide_eq_true (UScalar.eq_of_val_eq value)⟩

/-- The Time Exceeded `f` that the stack sends about the first fragment `z`, whose destination `dstU` it
takes in at its clock, is valid at the host with that address, and goes to its first hop. -/
theorem expire4_taken_reply {z : Zero} {dstU srcU from_ next : U32}
    {f : StackBoundary.Frame} {out : Ipv4Datagram} {quote : Slice U8}
    (mtu : c.mtu = c₀.mtu)
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (named : (takenFor4 s.host z.invoking).v4 = some dstU)
    (addressed : Addressed4 (hostTaking4 c e4 e6 g4 g6 s.host z.invoking) z.invoking .unicast)
    (trusted : V4HeaderTrusted z.invoking) (first : v4FragmentOffset z.invoking = 0) (more : v4MF z.invoking = true)
    (single : z.linkGroup = false) (kept : destination4 z.header = destination4 z.invoking)
    (sourceIs : source4 z.invoking = natBytes 4 srcU.val) (destinationIs : destination4 z.invoking = natBytes 4 dstU.val)
    (srcWord : BitVec.ofNat 32 (v4Src z.invoking) = srcU.bv) (dstWord : BitVec.ofNat 32 (v4Dst z.invoking) = dstU.bv)
    (named_ : srcU.val / 2 ^ 24 ≠ 0) (notClassE : srcU.val / 2 ^ 28 ≠ 15)
    (noError : ¬ zeroNoErrorAbout4 z)
    (quoted : wire quote.val = z.invoking.take (v4HeaderLen z.invoking + 8))
    (which : from_ = dstU ∨ IsLocal4 e4 from_)
    (found : (ipAdmissionView s.host).nextHop4 s.host.now from_ srcU 0#u8 = some next)
    (hop : f.nextHop = natBytes 4 next.val) (short : f.bytes.length ≤ c.mtu.val)
    (carries : StackEffect.CarriesCut c.mtu.val quote out f) (whole : Ipv4Whole out)
    (tos : out.header.tos.toNat = 0) (ttl : out.header.ttl.toNat = c.hop_limit.val)
    (icmp : out.header.protocol.toNat = 1) (from__ : out.header.src = from_.bv) (to_ : out.header.dst = srcU.bv)
    (payload : Icmp4Encodes (.timeExceeded 1 (wire quote.val)) out.payload) :
    TakenExpire4ReplyOk c₀ (hostOf c e4 e6 g4 g6) q.paths (takenFor4 s.host z.invoking)
      (selectRoute4 r4 srcU s.host.now) z [f] ∧
    FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) (selectRoute4 r4 srcU s.host.now) none)
      (takenFor4 s.host z.invoking)) q.paths (Whole.key4 f.bytes) f.nextHop := by
  have long : 20 ≤ z.invoking.length := trusted.1
  have config1280 := inv.cfgOk.toConfigOkWithMtu1280
  have sourceOk : validSource4 (hostOf c e4 e6 g4 g6) (natBytes 4 srcU.val) = true := by
    have valid := Addressed4.valid_source addressed
    rw [sourceIs] at valid; exact valid
  have sourceFacts : srcU.val / 2 ^ 28 ≠ 14 ∧ srcU.val / 2 ^ 24 ≠ 127 ∧
      srcU ≠ core.num.U32.MAX ∧ ¬ ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = srcU.val := by
    rw [validSource4_hostOf_iff] at sourceOk
    refine ⟨by omega, by omega, fun e => ?_, fun h => sourceOk (Or.inr (Or.inr h))⟩
    have value := congrArg UScalar.val e
    have top : core.num.U32.MAX.val = 4294967295 := by simp [core.num.U32.MAX, U32.rMax]
    rw [top] at value; exact sourceOk (Or.inl (Or.inr (by omega)))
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
    takenSingle sourceFacts trusted first more single kept destinationIs srcWord dstWord named_ notClassE
    (notError_of_not_zeroNoErrorAbout4 noError)
    quoted carries.1.choose_spec whole (by rw [ttl]; have := inv.cfgOk.hop_limit_pos; omega) icmp from__ to_ payload
  obtain ⟨part, cut, fits⟩ := carries4Reply_of_carriesCut (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6)
    q.paths carries quoted short
  have frameTos : f.tos = 0 := by
    obtain ⟨_, carried, same⟩ := carries.key
    rw [carried.2, ← tos]
    exact congrArg PathKey.tos same
  have first : FirstHop wide q.paths (Whole.key4 f.bytes) f.nextHop := by
    have keyIs : Whole.key4 f.bytes = ⟨false, natBytes 4 from_.val, natBytes 4 srcU.val, (0#u8 : U8).val⟩ := by
      rw [key4_of_carriesCut carries]; unfold Whole.key4Datagram
      rw [from__, to_, tos]; rfl
    rw [keyIs, hop]
    exact (takenFor4_firstHop inv noStale named
      (UScalar.eq_of_val_eq (congrArg BitVec.toNat srcWord).symm) which).mpr ⟨next, found, rfl⟩
  refine ⟨⟨by simp, noError, out, part, _, response, cut, fits, fun f' inside => ?_⟩, first⟩
  obtain rfl := List.mem_singleton.mp inside
  exact ⟨by rw [← mtu]; exact short, frameTos, first⟩

#print axioms takenFor4_state
#print axioms takenFor4_firstHop
#print axioms taken_no_expire4_reply
#print axioms expire4_taken_reply

end StackGlue.Poll
