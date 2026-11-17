import IpEchoContext4
import IpReassembly4

namespace IpSpec.Interface
open FictionetSpec.Ip

/-- Reassembly changes ECN, length and fragment flags, preserving the
addresses and options of fragment zero. The internal checksum is immaterial
to this semantic request context. -/
theorem reassembled4_context_parts (p : Bytes) (n code : Nat) :
    let h := reassembledEcn4 (header4 p) n code
    h.length = (header4 p).length ∧ v4Ihl h = v4Ihl (header4 p) ∧
    source4 h = source4 (header4 p) ∧ destination4 h = destination4 (header4 p) ∧
    h.drop 20 = (header4 p).drop 20 := by
  dsimp only
  refine ⟨by simp [reassembledEcn4,reassembled4], ?_, ?_, ?_, ?_⟩
  · simp [v4Ihl,reassembledEcn4,reassembled4,Reassembly4.byteAt_set]
  · simp [source4,slice,reassembledEcn4,reassembled4,Reassembly4.drop_set_lt]
  · simp [destination4,slice,reassembledEcn4,reassembled4,Reassembly4.drop_set_lt]
  · simp [reassembledEcn4,reassembled4,Reassembly4.drop_set_lt]

/-- The actual reassembled ICMP control and the RFC reassembly meaning
describe the same request. Header wire-checksum validity is needed only for
the received fragment, not for the engine's internal rebuilt header. -/
theorem received4_rebuilt_routes (cfg : Config) (valid : cfg.Valid) (now : Nat)
    (p : Bytes) (broadcast : Bool) (specific : Bytes)
    (wellFormed : WellFormed4 p) (addressed : Addressed4 cfg p broadcast) (clean : Clean4 p)
    (n code : Nat) (out : Bytes) (length : out.length=n)
    (sized : v4Ihl p*4+n≤65535) (ecn : code<4)
    (chosen : SpecDest cfg false (destination4 (reassembledEcn4 (header4 p) n code)) (some specific))
    (accepted : ValidIcmp (control4 (stampHeader4 now (some specific)
      (reassembledEcn4 (header4 p) n code)) out true (some specific))) :
    let h := reassembledEcn4 (header4 p) n code
    let c := control4 (stampHeader4 now (some specific) h) out true (some specific)
    let request := Reassembly4.rebuilt p n code out
    ipv4Meaning (h++out)=some request ∧ Received4 cfg c request specific ∧
      20≤h.length ∧ h.length=v4Ihl h*4 ∧ optionFault h.length (h.drop 20) 20=none ∧
      (frameIpv4Options 20 ((header4 c.header).drop 20)).error=none ∧
      request.header.options.filter Ipv4Option.isSourceRoute =
        framedSourceRoutes 20 ((header4 c.header).drop 20) ∧
      ¬Ipv4IncompleteSourceRoute request := by
  let h := reassembledEcn4 (header4 p) n code
  let c := control4 (stampHeader4 now (some specific) h) out true (some specific)
  let request := Reassembly4.rebuilt p n code out
  obtain ⟨long,version,ihl,total,fits,checksum⟩ := wellFormed
  have headerLength : (header4 p).length=v4Ihl p*4 := by
    simp only [header4,List.length_take]
    omega
  have headerLong : 20≤(header4 p).length := by omega
  have headerIhl : v4Ihl (header4 p)=v4Ihl p := by
    change byteAt (p.take (v4Ihl p*4)) 0%16=byteAt p 0%16
    rw [Reassembly4.byteAt_take p _ 0 (by omega)]
  obtain ⟨hLength,hIhl,hSource,hDestination,hOptions⟩ := reassembled4_context_parts p n code
  change h.length=_ at hLength
  change v4Ihl h=_ at hIhl
  change source4 h=_ at hSource
  change destination4 h=_ at hDestination
  change h.drop 20=_ at hOptions
  have hLong : 20≤h.length := by omega
  have hExact : h.length=v4Ihl h*4 := by rw [hLength,hIhl,headerIhl,headerLength]
  have hSound : optionFault h.length (h.drop 20) 20=none := by
    rw [hLength,hOptions,headerLength]
    exact clean.1
  have source : source4 h=source4 p := hSource.trans (take_source4 p _ (by omega))
  have destination : destination4 h=destination4 p := hDestination.trans (take_destination4 p _ (by omega))
  have sl : (source4 p).length=4 := by
    simp only [source4,slice,List.length_take,List.length_drop]
    omega
  have dl : (destination4 p).length=4 := by
    simp only [destination4,slice,List.length_take,List.length_drop]
    omega
  have specificLength := specific4_length cfg valid (destination4 h) specific
    (by rw [destination]; exact dl) chosen
  obtain ⟨_,_,headerExact,framed,routes⟩ :=
    stampHeader4_routes now specific h specificLength hLong hExact hSound
  obtain ⟨stampedSource,stampedDestination⟩ := stamp_addresses now (some specific) h hLong
  have received : Received4 cfg c request specific := {
    valid := valid
    family := rfl
    accepted := accepted
    destined := by change destined4 cfg (destination4 (stampHeader4 now (some specific) h))=true
                   rw [stampedDestination,destination]; exact addressed.1
    source := by change validSource4 cfg (source4 (stampHeader4 now (some specific) h))=true
                 rw [stampedSource,source]; exact addressed.2.1
    sourceLength := by change (source4 (stampHeader4 now (some specific) h)).length=4
                       rw [stampedSource,source]; exact sl
    destinationLength := by change (destination4 (stampHeader4 now (some specific) h)).length=4
                            rw [stampedDestination,destination]; exact dl
    spec := rfl
    specific := by change SpecDest cfg false (destination4 (stampHeader4 now (some specific) h)) (some specific)
                   rw [stampedDestination]; exact chosen
    payload := rfl
    src := by change BitVec.ofNat 32 (v4Src p)=addr4 (source4 (stampHeader4 now (some specific) h))
              rw [stampedSource,source,Reassembly4.src_of]; rfl
    dst := by change BitVec.ofNat 32 (v4Dst p)=addr4 (destination4 (stampHeader4 now (some specific) h))
              rw [stampedDestination,destination,Reassembly4.dst_of]; rfl }
  obtain ⟨original,opts,meaning,interpreted,optionMeanings,_,_⟩ :=
    meaning4 p ⟨long,version,ihl,total,fits,checksum⟩ clean.1
  have sameOptions : request.header.options=original.header.options := by
    change Reassembly4.optionsOf p=original.header.options
    rw [optionMeanings]
    unfold Reassembly4.optionsOf
    rw [←options_area,interpreted]
  have originalRoutes : original.header.options.filter Ipv4Option.isSourceRoute =
      framedSourceRoutes 20 ((header4 p).drop 20) := by
    rw [optionMeanings,interpreted_options _ false _ interpreted]
    simp [framedSourceRoutes,List.map_map,Function.comp_def]
  refine ⟨Reassembly4.meaning_rebuilt p ⟨long,version,ihl,total,fits,checksum⟩ clean.1
    n code out length sized ecn,received,hLong,hExact,hSound,?_,?_,?_⟩
  · change (frameIpv4Options 20 ((header4 (stampHeader4 now (some specific) h)).drop 20)).error=none
    rw [headerExact]
    exact framed
  · change request.header.options.filter Ipv4Option.isSourceRoute =
      framedSourceRoutes 20 ((header4 (stampHeader4 now (some specific) h)).drop 20)
    rw [headerExact,routes,hOptions,sameOptions]
    exact originalRoutes
  · intro incomplete
    have same : Ipv4IncompleteSourceRoute original := by
      change ∃ o∈request.header.options,o.incompleteRoute=true at incomplete
      rw [sameOptions] at incomplete
      exact incomplete
    have opened := (routeOpen4_iff p ⟨long,version,ihl,total,fits,checksum⟩ clean.1 original meaning).mpr same
    rw [clean.2] at opened
    cases opened

#print axioms reassembled4_context_parts
#print axioms received4_rebuilt_routes
end IpSpec.Interface
