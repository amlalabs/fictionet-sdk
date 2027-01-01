import Link.Facts.Core
import Link.Spec.HostRules
import StackBoundary

section

namespace Link
namespace Arp

private theorem map_fst_lock_zero (now : Nat) (st : Station) (p : Packet) (tbl : TimedTable)
    (hmono : ∀ ea ∈ tbl, ea.2.changed ≤ now) :
    (tbl.map fun ea =>
      if ea.1.pro == p.pro && ea.1.spa == p.spa then
        if mergeOverrides 0 now ea.2.changed ea.1.sha st p then
          ({ ea.1 with sha := p.sha }, ea.2.merge now (ea.1.sha != p.sha) (confirms st p))
        else ea
      else ea).map Prod.fst =
    (tbl.map Prod.fst).map fun e =>
      if e.pro == p.pro && e.spa == p.spa then { e with sha := p.sha } else e := by
  induction tbl with
  | nil => rfl
  | cons ea rest ih =>
    have hhead : ea.2.changed ≤ now := hmono ea (by simp)
    have htail : ∀ x ∈ rest, x.2.changed ≤ now := fun x hx => hmono x (by simp [hx])
    have hov : mergeOverrides 0 now ea.2.changed ea.1.sha st p = true := by
      unfold mergeOverrides
      simp [hhead]
    simp only [List.map_cons, hov, ↓reduceIte]
    congr 1
    · by_cases h : (ea.1.pro == p.pro && ea.1.spa == p.spa) = true <;> simp [h]
    · exact ih htail

private theorem any_map_fst (p : Packet) (tbl : TimedTable) :
    (tbl.any fun ea => ea.1.pro == p.pro && ea.1.spa == p.spa) =
    ((tbl.map Prod.fst).any fun e => e.pro == p.pro && e.spa == p.spa) := by
  induction tbl with
  | nil => rfl
  | cons ea rest ih => simp only [List.map_cons, List.any_cons, ih]

/-- With a zero lock time and monotonic timestamps, the lock-time profile
clause produces the same table entries and reply as RFC 826's `receive`. -/
theorem receiveWithLock_zero (now : Nat) (st : Station) (chk : OptionalChecks)
    (tbl : TimedTable) (p : Packet) (hmono : ∀ ea ∈ tbl, ea.2.changed ≤ now) :
    ((receiveWithLock 0 now st chk tbl p).1.map Prod.fst,
     (receiveWithLock 0 now st chk tbl p).2) =
    receive st chk (tbl.map Prod.fst) p := by
  unfold receiveWithLock receive
  by_cases h1 : p.hrd ≠ st.hrd
  · simp [h1]
  simp only [h1, ↓reduceIte]
  by_cases h2 : chk.hln ∧ p.sha.length ≠ st.hw.length
  · simp [h2]
  simp only [h2, ↓reduceIte]
  cases hf : st.addrs.find? (·.1 == p.pro) with
  | none => rfl
  | some pair =>
    rcases pair with ⟨_, myAddr⟩
    dsimp only
    by_cases h3 : chk.pln ∧ p.spa.length ≠ myAddr.length
    · simp [h3]
    simp only [h3, ↓reduceIte]
    have htbl1 := map_fst_lock_zero now st p tbl hmono
    have hmerge := any_map_fst p tbl
    cases h4 : st.addrs.contains (p.pro, p.tpa) with
    | false =>
      simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
      exact congrArg (fun t => (t, none)) htbl1
    | true =>
      simp only [eq_self, not_true_eq_false, ↓reduceIte]
      by_cases h5 : p.op ≠ opRequest
      · simp only [ne_eq, h5, not_false_eq_true, ↓reduceIte]
        rw [← hmerge]
        cases (tbl.any fun ea => ea.1.pro == p.pro && ea.1.spa == p.spa) || !chk.adds
        · simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
          exact congrArg (fun t => (t ++ [⟨p.pro, p.spa, p.sha⟩], none)) htbl1
        · simp only [eq_self, ↓reduceIte]
          exact congrArg (fun t => (t, none)) htbl1
      · simp only [h5, ↓reduceIte]
        rw [← hmerge]
        cases (tbl.any fun ea => ea.1.pro == p.pro && ea.1.spa == p.spa) || !chk.adds
        · simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
          exact congrArg (fun t => (t ++ [⟨p.pro, p.spa, p.sha⟩], some _)) htbl1
        · simp only [eq_self, ↓reduceIte]
          exact congrArg (fun t => (t, some _)) htbl1

/-- For a valid individual peer sender hardware address, `receiveFiltered`
agrees with RFC 826's `receive`. -/
theorem receiveFiltered_valid (st : Station) (chk : OptionalChecks)
    (tbl : Table) (p : Packet) (hvalid : invalidSenderHw st.hw p.sha = false) :
    receiveFiltered st chk tbl p = receive st chk tbl p := by
  unfold receiveFiltered
  simp [hvalid]

/-- For a valid individual peer sender hardware address, `receiveProfile`
agrees with `receiveWithLock`. -/
theorem receiveProfile_valid (lockMs now : Nat) (st : Station) (chk : OptionalChecks)
    (tbl : TimedTable) (p : Packet) (hvalid : invalidSenderHw st.hw p.sha = false) :
    receiveProfile lockMs now st chk tbl p = receiveWithLock lockMs now st chk tbl p := by
  unfold receiveProfile
  simp [hvalid]

end Arp
namespace Eth
/-- a) The station's individual address is recognized. -/
theorem Recognition.recognizes_station (r : Recognition) : r.Recognizes r.station :=
  .inr (.inl rfl)

/-- b) The broadcast address is recognized. -/
theorem Recognition.recognizes_broadcast (r : Recognition) : r.Recognizes broadcast :=
  .inr (.inr (.inl rfl))

/-- An active group address is recognized. -/
theorem Recognition.recognizes_active (r : Recognition) {m : Mac} (h : r.active m = true) :
    r.Recognizes m :=
  .inr (.inr (.inr h))

/-- In promiscuous receive mode every frame is recognized. -/
theorem Recognition.recognizes_promiscuous (r : Recognition) (h : r.promiscuous = true)
    (dst : Mac) : r.Recognizes dst :=
  .inl h

/-- Out of promiscuous mode, nothing else is: not another station's
individual address, nor a group address that is not active. -/
theorem Recognition.not_recognizes (r : Recognition) {dst : Mac} (hp : r.promiscuous = false)
    (hs : dst ≠ r.station) (hb : dst ≠ broadcast) (ha : r.active dst = false) :
    ¬ r.Recognizes dst := by
  rintro (h | h | h | h)
  · rw [hp] at h; exact Bool.noConfusion h
  · exact hs h
  · exact hb h
  · rw [ha] at h; exact Bool.noConfusion h

/-- At `maxMtu = maxClientData` (1500), `Eth.SendsIpv4UpTo` agrees with
canonical `Eth.SendsIpv4`. -/
theorem sendsIpv4UpTo_maxClientData_iff (st : Arp.Station) (tbl : Arp.Table)
    (f : StackBoundary.Frame) (out : Ipv4Sent) (isBroadcast : Bytes → Prop) :
    SendsIpv4UpTo maxClientData st tbl f out isBroadcast ↔
      SendsIpv4 st tbl f out isBroadcast := by
  cases out with
  | frame wire =>
    unfold SendsIpv4UpTo SendsIpv4
    simp only [Eth.ipv4EncodesUpTo_maxClientData_iff]
  | request wire =>
    rfl

theorem isGroup_broadcast : isGroup broadcast = true := by decide

/-- Out of promiscuous mode, the one individual address recognized is the
station's own. -/
theorem Recognition.recognizes_individual (r : Recognition) {dst : Mac}
    (hp : r.promiscuous = false) (hi : isGroup dst = false) :
    r.Recognizes dst ↔ dst = r.station := by
  constructor
  · rintro (h | h | h | h)
    · rw [hp] at h; exact Bool.noConfusion h
    · exact h
    · subst h; rw [isGroup_broadcast] at hi; exact Bool.noConfusion hi
    · rw [r.active_group dst h] at hi; exact Bool.noConfusion hi
  · rintro rfl; exact r.recognizes_station

end Eth
namespace Eth
/-- A frame the station does not recognize goes nowhere. -/
theorem HandsUp.unrecognized {r : Recognition} {f : Frame}
    {out : Option (StackBoundary.IpInput Bytes)} (h : HandsUp r f out) (hn : ¬ r.Recognizes f.dst) :
    out = none := by
  unfold HandsUp at h
  simpa only [hn, false_and, ↓reduceIte] using h

/-- A frame on a VLAN goes nowhere. -/
theorem HandsUp.tagged {r : Recognition} {f : Frame}
    {out : Option (StackBoundary.IpInput Bytes)} (h : HandsUp r f out) (ht : ¬ f.NoVlan) :
    out = none := by
  unfold HandsUp at h
  simpa only [ht, false_and, and_false, ↓reduceIte] using h

/-- Negative: an IPv4 frame to the station's own address on VLAN 42 does not
go to IP. -/
theorem tagged_not_up (r : Recognition) (src : Mac) (d : Bytes) (x : StackBoundary.IpInput Bytes) :
    ¬ HandsUp r ⟨r.station, src, some (tciOf 0 42), .typed etherTypeIPv4 d⟩ (some x) := by
  intro h
  exact absurd (h.tagged (by unfold Frame.NoVlan; simp [tciOf])) (by simp)

/-- Positive: the same frame untagged goes to IP whole, as unicast. -/
theorem untagged_up (r : Recognition) (src : Mac) (d : Bytes) :
    HandsUp r ⟨r.station, src, none, .typed etherTypeIPv4 d⟩ (some (.ipv4 d .unicast)) := by
  have hb : r.station ≠ broadcast := fun h => by
    have hi := r.station_individual
    rw [h] at hi
    exact absurd hi (by decide)
  have hc : cast r.station = .unicast := by simp [cast, hb, r.station_individual]
  unfold HandsUp
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨r.recognizes_station, by unfold Frame.NoVlan; simp, fun ⟨_, h, _⟩ => by rw [hc] at h; cases h⟩)]
  simp [HandsUpClient, hc]

/-- Positive: the same frame with a tag of VLAN number 0 and priority 5 goes to IP
whole, as unicast. -/
theorem priority_tagged_up (r : Recognition) (src : Mac) (d : Bytes) :
    HandsUp r ⟨r.station, src, some (tciOf 0xA0 0), .typed etherTypeIPv4 d⟩ (some (.ipv4 d .unicast)) := by
  have hb : r.station ≠ broadcast := fun h => by
    have hi := r.station_individual
    rw [h] at hi
    exact absurd hi (by decide)
  have hc : cast r.station = .unicast := by simp [cast, hb, r.station_individual]
  unfold HandsUp
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨r.recognizes_station, by unfold Frame.NoVlan; simp [tciOf], fun ⟨_, h, _⟩ => by rw [hc] at h; cases h⟩)]
  simp [HandsUpClient, hc]

/-- Every frame has exactly one recommended hand-up. -/
theorem handsUpRecommended_unique {r : Recognition} {f : Frame}
    {a b : Option (StackBoundary.IpInput Bytes)}
    (ha : HandsUpRecommended r f a) (hb : HandsUpRecommended r f b) : a = b := by
  obtain ⟨ha, ra⟩ := ha
  obtain ⟨hb, rb⟩ := hb
  unfold HandsUp at ha hb
  by_cases hr : r.Recognizes f.dst ∧ f.NoVlan ∧ ¬ OwnMulticast r f
  swap
  · simp only [hr, ↓reduceIte] at ha hb; rw [ha, hb]
  simp only [hr] at ha hb
  obtain ⟨hr, htag, hno⟩ := hr
  unfold HandsUpClient at ha hb
  cases hp : f.payload with
  | typed etherType data =>
    rw [hp] at ha hb
    dsimp only at ha hb
    by_cases h4 : etherType = etherTypeIPv4
    · simp only [h4, ↓reduceIte] at ha hb; rw [ha, hb]
    · simp only [h4, ↓reduceIte] at ha hb
      by_cases h6 : etherType = etherTypeIPv6
      · simp only [h6, ↓reduceIte] at ha hb; rw [ha, hb]
      · simp only [h6, ↓reduceIte] at ha hb; rw [ha, hb]
  | llc llc =>
    rw [hp] at ha hb
    dsimp only at ha hb
    cases hs : snapClient llc with
    | none => rw [hs] at ha hb; rw [ha, hb]
    | some client =>
      obtain ⟨etherType, data⟩ := client
      rw [hs] at ha hb
      dsimp only at ha hb
      by_cases h4 : etherType = etherTypeIPv4
      · subst h4
        rw [ra llc data hr htag hno hp hs, rb llc data hr htag hno hp hs]
      · simp only [h4, ↓reduceIte] at ha hb; rw [ha, hb]

end Eth
namespace Nd
/-- Plain ICMPv6 is unauthenticated regardless of what the provider would
return if called on bytes outside the actual Next Header chain. -/
theorem Opened.next_ne_upper {layer : Ipv6Layer} {packet icmp : Bytes} {sending first : Bool}
    {next : Nat} {wire headers : Bytes} {extra : Nat} {route : Option Ip6}
    {chain : Link.Nd.ExtensionChain layer packet icmp sending first next wire headers extra route}
    (opened : Opened chain) : next ≠ 58 := by
  cases opened with
  | security _ securityHeader => omega
  | options _ _ _ _ _ _ _ kindOk _ _ _ _ => rcases kindOk with h | h <;> omega
  | routing => decide

theorem Opened.not_upper {layer : Ipv6Layer} {packet icmp : Bytes} {sending first : Bool} :
    ¬ Opened (Link.Nd.ExtensionChain.upper (layer := layer) (packet := packet)
      (icmp := icmp) (sending := sending) first) := by
  intro h
  exact h.next_ne_upper rfl

namespace AuthenticationExamples
theorem ahTail (packet : Bytes) (first : Bool) :
    Link.Nd.ExtensionChain ahProvider packet [] false first 51 ahHeader
    ahHeader 0 none :=
  .authentication first ahHeader [] [] 0 none (by decide) (by decide) (by decide)
    (by simp) (by rfl) (.upper false)

theorem ahChain : Link.Nd.ExtensionChain ahProvider ahHeader [] false true 51 ahHeader
    ahHeader 0 none := ahTail ahHeader true

theorem nestedChain : Link.Nd.ExtensionChain nestedProvider espWire [] false true 50
    espWire ahHeader 10 none :=
  .esp true espWire ahHeader ahHeader 51 0 none (by decide) (by decide) (by decide)
    (.authentication false ahHeader [] [] 0 none (by decide) (by decide) (by decide)
      (by simp) (by decide) (.upper false))

theorem optionsChain : Link.Nd.ExtensionChain ahProvider (optionsHeader ++ ahHeader) []
    false true 60 (optionsHeader ++ ahHeader) (optionsHeader ++ ahHeader) 0 none :=
  .options true 60 optionsHeader ahHeader ahHeader 0 none (Or.inr rfl)
    (by decide) (by decide) (fun _ => Link.Nd.optionsSkip_replicate_zero 6)
    (ahTail (optionsHeader ++ ahHeader) false)

/-- Routing headers are traversed as well (RFC 8200 section 4.4). -/
theorem routingChain : Link.Nd.ExtensionChain ahProvider (optionsHeader ++ ahHeader) []
    false true 43 (optionsHeader ++ ahHeader) (optionsHeader ++ ahHeader) 0 none :=
  .routing true optionsHeader ahHeader ahHeader 0 none none (by decide) (fun _ => by decide)
    (by decide) (ahTail (optionsHeader ++ ahHeader) false)

end AuthenticationExamples
end Nd
end Link

end
