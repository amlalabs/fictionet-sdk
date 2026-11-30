import Link.Facts.Core
import Link.Spec.HostRules
import StackBoundary

section

namespace Link
namespace Arp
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

/-- A tagged frame goes nowhere. -/
theorem HandsUp.tagged {r : Recognition} {f : Frame}
    {out : Option (StackBoundary.IpInput Bytes)} (h : HandsUp r f out) (ht : f.tag ≠ none) :
    out = none := by
  unfold HandsUp at h
  simpa only [ht, false_and, and_false, ↓reduceIte] using h

/-- Negative: an IPv4 frame to the station's own address on VLAN 42 does not
go to IP. -/
theorem tagged_not_up (r : Recognition) (src : Mac) (d : Bytes) (x : StackBoundary.IpInput Bytes) :
    ¬ HandsUp r ⟨r.station, src, some (tciOf 0 42), .typed etherTypeIPv4 d⟩ (some x) := by
  intro h
  exact absurd (h.tagged (by simp)) (by simp)

/-- Positive: the same frame untagged goes to IP whole, as unicast. -/
theorem untagged_up (r : Recognition) (src : Mac) (d : Bytes) :
    HandsUp r ⟨r.station, src, none, .typed etherTypeIPv4 d⟩ (some (.ipv4 d .unicast)) := by
  have hb : r.station ≠ broadcast := fun h => by
    have hi := r.station_individual
    rw [h] at hi
    exact absurd hi (by decide)
  have hc : cast r.station = .unicast := by simp [cast, hb, r.station_individual]
  unfold HandsUp
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨r.recognizes_station, rfl, fun ⟨_, h, _⟩ => by rw [hc] at h; cases h⟩)]
  simp [HandsUpClient, hc]

/-- Every frame has exactly one recommended hand-up. -/
theorem handsUpRecommended_unique {r : Recognition} {f : Frame}
    {a b : Option (StackBoundary.IpInput Bytes)}
    (ha : HandsUpRecommended r f a) (hb : HandsUpRecommended r f b) : a = b := by
  obtain ⟨ha, ra⟩ := ha
  obtain ⟨hb, rb⟩ := hb
  unfold HandsUp at ha hb
  by_cases hr : r.Recognizes f.dst ∧ f.tag = none ∧ ¬ OwnMulticast r f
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
