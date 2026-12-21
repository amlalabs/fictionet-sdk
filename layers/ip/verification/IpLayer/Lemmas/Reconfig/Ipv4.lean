import IpLayer.Step.DropTo

/-! # What IP's IPv4 state keeps when its IPv6 addresses or default router change

The IPv4 parts of IP's invariant read the host configuration only through its IPv4 addresses,
gateway and timers, and the paths only through their IPv4 route cache entries: dropping the IPv6
entries keeps the routing invariant (`pathsInv_strip6`), an IPv4 first hop stays
(`firstHop4_reconfig`), and so do the reassembly table's invariant (`reasmInv_reconfig`), an owed
IPv4 frame (`owedFrameOk_reconfig4`) and an IPv4 reassembly's time-out (`v4Expirable_reconfig`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerQueue IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerReconfig

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The paths with the IPv6 route cache entries dropped (`Whole.Reconfigured`). -/
def strip6 (st : HostPaths) : HostPaths := { st with routes := st.routes.filter (fun e => !e.key.ipv6) }

theorem strip6_route (st : HostPaths) (k : PathKey) (hk : k.ipv6 = false) :
    (strip6 st).route k = st.route k := by
  unfold strip6 HostPaths.route
  rw [List.find?_filter]
  congr 1
  funext e
  by_cases h : e.key = k
  · subst h; simp [hk]
  · simp [h]

/-- Dropping the IPv6 route cache entries keeps the routing invariant, for any IPv6 gateway. -/
theorem pathsInv_strip6 {c c' : Config} (hg4 : c'.gateway4 = c.gateway4) (hmtu : c'.mtu = c.mtu)
    {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths} (h : PathsInv c redir st) :
    PathsInv c' redir (strip6 st) := by
  obtain ⟨hf, hpa, hrt, hred⟩ := h
  refine ⟨hf, by rw [hmtu]; exact hpa, fun e he => ?_, fun rs rd rt rg hr => ?_⟩
  · have he' := List.mem_filter.mp he
    have hv4 : e.key.ipv6 = false := by simpa using he'.2
    refine ⟨fun h6 => (by rw [hv4] at h6; cases h6), fun h4 => ?_⟩
    rw [hg4]
    exact (hrt e he'.1).2 h4
  · obtain ⟨g, hr'⟩ := hred rs rd rt rg hr
    exact ⟨by rw [hg4]; exact g, by rw [strip6_route _ _ rfl]; exact hr'⟩

/-- An IPv4 first hop does not depend on IP's IPv6 addresses, its IPv6 gateway, or the IPv6
route cache entries. -/
theorem firstHop4_reconfig (c : Config) (gw : U128) (e4 : List Cidr4) (e6 e6' : List Cidr6)
    (g4 : List U32) (g6 : List U128) (st st' : HostPaths) (hf : st'.failed = st.failed)
    (k : PathKey) (hk : k.ipv6 = false) (hr : st'.route k = st.route k) (hop : List UInt8)
    (h : FirstHop (hostOf c e4 e6 g4 g6) st k hop) :
    FirstHop (hostOf { c with gateway6 := gw } e4 e6' g4 g6) st' k hop := by
  have hd : direct (hostOf { c with gateway6 := gw } e4 e6' g4 g6) k.ipv6 k.source k.destination =
      direct (hostOf c e4 e6 g4 g6) k.ipv6 k.source k.destination := by
    simp only [direct, hk, Bool.false_eq_true, ↓reduceIte]
    rw [direct4_indep, direct4_indep c e4 e6 g4 g6]
    rfl
  have hrep : ∀ g, Replaceable (hostOf { c with gateway6 := gw } e4 e6' g4 g6) st' k.ipv6 g ↔
      Replaceable (hostOf c e4 e6 g4 g6) st k.ipv6 g := by
    intro g; unfold Replaceable; rw [hf]; rfl
  have hlegal : ∀ g, LinkBroadcastLegal (hostOf { c with gateway6 := gw } e4 e6' g4 g6) k g ↔
      LinkBroadcastLegal (hostOf c e4 e6 g4 g6) k g := by
    intro g
    simp only [LinkBroadcastLegal, linkBroadcastLegal, linkBroadcastHop, broadcastTo4, hostOf_broadcast4]
  cases h with
  | onLink here => exact .onLink (hd.trans here)
  | cached e remote found usable legal =>
    exact .cached e (hd.trans remote) (hr.trans found) (fun u => usable ((hrep _).mp u))
      ((hlegal _).mpr legal)
  | byDefault _ remote noEntry listed usable legal =>
    refine .byDefault _ (hd.trans remote) (fun e he => (hrep _).mpr (noEntry e (hr.symm.trans he)))
      ?_ (fun u => usable ((hrep _).mp u)) ((hlegal _).mpr legal)
    simp only [defaultGateways, hk, Bool.false_eq_true, ↓reduceIte] at listed ⊢
    exact listed

/-- A reassembly matched to its slot under one host configuration is matched under any with the
same IPv4 addresses and timeouts: `SlotMatches` reads only `timeout` and `destined4`. -/
theorem slotMatches_reconfig (c : Config) (gw : U128) (e4 : List Cidr4) (e6 e6' : List Cidr6)
    (g4 : List U32) (g6 : List U128) {dataMax : Nat} {bs : Slice U8} {i : Nat} {sl : reasm.Slot}
    {k : Key} {q : Reassembly} (h : SlotMatches (hostOf c e4 e6 g4 g6) dataMax bs i sl k q) :
    SlotMatches (hostOf { c with gateway6 := gw } e4 e6' g4 g6) dataMax bs i sl k q := by
  have ht : timeout (hostOf { c with gateway6 := gw } e4 e6' g4 g6) k = timeout (hostOf c e4 e6 g4 g6) k := by
    cases k <;> rfl
  have hd : destined4 (hostOf { c with gateway6 := gw } e4 e6' g4 g6) = destined4 (hostOf c e4 e6 g4 g6) := rfl
  exact
    { keyEq := h.keyEq
      keyCanon := h.keyCanon
      phaseMatch := h.phaseMatch
      deadlineEq := by rw [ht]; exact h.deadlineEq
      firstEq := h.firstEq
      timeoutEq := by rw [ht]; exact h.timeoutEq
      lastWitness := h.lastWitness
      gathering := by rw [hd]; exact h.gathering }

/-- The reassembly table's invariant holds under the reconfigured host. -/
theorem reasmInv_reconfig (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (gw : U128) (e4 : List Cidr4) (e6 e6' : List Cidr6) (g4 : List U32) (g6 : List U128)
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {qr : List (Key × Reassembly)}
    (h : ReasmInv mem (hostOf c e4 e6 g4 g6) r qr) :
    ReasmInv mem (hostOf { c with gateway6 := gw } e4 e6' g4 g6) r qr := by
  refine { wf := h.wf, pairwise := h.pairwise, matchSlices := fun ss bs h1 h2 => ?_ }
  obtain ⟨a, b, d⟩ := h.matchSlices ss bs h1 h2
  refine ⟨a, fun i hi hl ha => ?_, fun k q hk => ?_⟩
  · obtain ⟨q, hq, hm⟩ := b i hi hl ha
    exact ⟨q, hq, slotMatches_reconfig c gw e4 e6 e6' g4 g6 hm⟩
  · obtain ⟨i, hi⟩ := d k q hk
    exact ⟨i,
      { lt_count := hi.lt_count
        lt_len := hi.lt_len
        active := hi.active
        slot_matches := slotMatches_reconfig c gw e4 e6 e6' g4 g6 hi.slot_matches }⟩

/-- A frame carrying an IPv4 datagram is not an IPv6 packet. -/
theorem not_ipv6_of_encodes {d : Ipv4Datagram} {b : List UInt8} (h : Ipv4Encodes d b) :
    decide (b.length ≥ 40 ∧ byteAt b 0 / 16 = 6) = false := by
  simp only [decide_eq_false_iff_not, not_and]
  intro h40 h6
  exact h.1 .badVersion ⟨by omega, by unfold v4Version; omega⟩

/-- An owed IPv4 frame stays ready for `Step.out` when IP's IPv6 addresses and gateway change. -/
theorem owedFrameOk_reconfig4 (c : Config) (gw : U128) (e4 : List Cidr4) (e6 e6' : List Cidr6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32))
    (f : StackBoundary.Frame) (hv4 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false)
    (valid : OwedFrameOk c e4 e6 g4 g6 redir f) :
    OwedFrameOk { c with gateway6 := gw } e4 e6' g4 g6 redir f := by
  obtain ⟨carried, _⟩ := valid.2.2.1 hv4
  obtain ⟨data, datagram⟩ := IpLayerSend.owed_ipv4 carried
  obtain ⟨source, destination, tos, key⟩ :=
    IpLayerRedirect.key4_form f.bytes (IpLayerRedirect.ipv4Meaning_len datagram.meaning)
  refine ⟨valid.1, valid.2.1, valid.2.2.1, fun current currentPaths => ?_⟩
  have stripped := pathsInv_strip6 (c := { c with gateway6 := gw }) (c' := c) rfl rfl currentPaths
  have old := (valid.2.2.2 _ stripped).1
  simp only [hv4, Bool.false_eq_true, ↓reduceIte, key] at old
  obtain ⟨hop, chosen, same⟩ := IpLayerRedirect.owedHop4 c e4 e6 g4 g6 redir _ stripped
    source destination tos f.nextHop old
  have route := firstHop4_of_hop4For { c with gateway6 := gw } e4 e6' g4 g6
    redir current currentPaths source destination tos
  have chosenAfter :
      hop4For { c with gateway6 := gw } e4 redir source destination tos = some hop := chosen
  rw [chosenAfter] at route
  simpa only [hv4, Bool.false_eq_true, ↓reduceIte, key, same] using route

/-- Each frame of an IPv4 reply carries an IPv4 datagram, so none is an IPv6 packet. -/
theorem carries4Reply_not_ipv6 {limit : Nat} {out : Ipv4Datagram} {fs : List StackBoundary.Frame}
    (h : Whole.Carries4Reply limit out fs) :
    ∀ f ∈ fs, decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false := by
  intro f hf
  rcases h with ⟨g, rfl, hc, -⟩ | ⟨-, dgs, -, hlen, hall⟩
  · rw [List.mem_singleton.mp hf]; exact not_ipv6_of_encodes hc.1
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
    have hj' : j < dgs.length := by omega
    have hp : (dgs[j], fs[j]) ∈ dgs.zip fs := by
      have := List.getElem_mem (l := dgs.zip fs) (n := j) (by simp; omega)
      simpa [List.getElem_zip] using this
    exact not_ipv6_of_encodes (hall _ hp).1.1

/-- The IPv4 reassembly time-out rule does not depend on IP's IPv6 addresses, its IPv6 gateway,
or the IPv6 route cache entries: an entry that may expire under the old configuration and paths
may under the new. -/
theorem v4Expirable_reconfig (c : Config) (gw : U128) (e4 : List Cidr4) (e6 e6' : List Cidr6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (r : Reassembly)
    (h : ∀ st, PathsInv c redir st → RedirUsable e4 c redir →
      V4ExpirableWith (hostOf c e4 e6 g4 g6) st (OwedFrameOk c e4 e6 g4 g6 redir) r)
    (st : HostPaths) (hp : PathsInv { c with gateway6 := gw } redir st)
    (hru : RedirUsable e4 { c with gateway6 := gw } redir) :
    V4ExpirableWith (hostOf { c with gateway6 := gw } e4 e6' g4 g6) st
      (OwedFrameOk { c with gateway6 := gw } e4 e6' g4 g6 redir) r := by
  have stripped := pathsInv_strip6 (c := { c with gateway6 := gw }) (c' := c) rfl rfl hp
  have back : ∀ k hop, k.ipv6 = false →
      FirstHop (hostOf { c with gateway6 := gw } e4 e6' g4 g6) st k hop →
      FirstHop (hostOf c e4 e6 g4 g6) (strip6 st) k hop := fun k hop hk fh =>
    firstHop4_reconfig { c with gateway6 := gw } c.gateway6 e4 e6' e6 g4 g6 st (strip6 st) rfl k hk
      (strip6_route st k hk) hop fh
  rcases h (strip6 st) stripped hru with hs | hne
  · left
    rcases hs with hz | ha | ⟨z, hz, hq⟩
    · exact Or.inl hz
    · exact Or.inr (Or.inl ha)
    · refine Or.inr (Or.inr ⟨z, hz, ?_⟩)
      rcases hq with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr fun out x resp ⟨hop, fh⟩ => h4 out x resp ⟨hop, back _ hop rfl fh⟩))
  · right
    obtain ⟨rep⟩ := hne
    have hlim : (strip6 st).sendLimit (hostOf c e4 e6 g4 g6) (Whole.key4Datagram rep.out) =
        st.sendLimit (hostOf { c with gateway6 := gw } e4 e6' g4 g6) (Whole.key4Datagram rep.out) := by
      simp only [HostPaths.sendLimit, discovers, Whole.key4Datagram, Bool.false_eq_true, ↓reduceIte]
      rfl
    exact ⟨
      { owe := rep.owe
        z := rep.z
        out := rep.out
        x := rep.x
        owe_ne := rep.owe_ne
        owe_ok := fun f hf => owedFrameOk_reconfig4 c gw e4 e6 e6' g4 g6 redir f
          (carries4Reply_not_ipv6 rep.carries f hf) (rep.owe_ok f hf)
        zero_eq := rep.zero_eq
        not_abandoned := rep.not_abandoned
        owed_about := rep.owed_about
        carries := by rw [← hlim]; exact rep.carries
        response := rep.response }⟩

end IpLayerReconfig
