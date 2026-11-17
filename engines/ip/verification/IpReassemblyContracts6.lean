import IpReassembly6

set_option maxRecDepth 4096

namespace IpSpec.Reassembly6

open FictionetSpec.Ip (Ipv6Config Ipv6Fragment Ipv6ExtEntry walkChain ipv6Walk ipv6Meaning
  Ipv6FragmentOf)

theorem protocolWalk_eq {a b : FictionetSpec.Ip.ChainWalk}
    (exts : a.exts = b.exts) (soft : a.soft = b.soft) (result : a.result = b.result) : a = b := by
  cases a
  cases b
  cases exts
  cases soft
  cases result
  rfl

/-- Every extension-header position returned by the protocol walker is at or
after the position at which that walk began. -/
theorem protocol_walkChain_position {cfg : Ipv6Config} {pl nh nhPos pos base : Nat}
    {fromHeader : Bool} {l : List UInt8} {e : Ipv6ExtEntry}
    (member : e ∈ (walkChain cfg pl nh nhPos fromHeader pos l base).exts) : pos ≤ e.pos := by
  rw [walkChain] at member
  split at member
  · cases member
  · split at member
    · cases member
    · split at member
      · split at member
        · cases member
        · split at member
          · dsimp only at member
            split at member
            · split at member
              · cases member
              · dsimp only at member
                rcases List.mem_cons.mp member with same | later
                · cases same; exact Nat.le_refl _
                · have bound := protocol_walkChain_position later
                  omega
            · split at member
              · cases member
              · dsimp only at member
                rcases List.mem_cons.mp member with same | later
                · cases same; exact Nat.le_refl _
                · have bound := protocol_walkChain_position later
                  omega
          · cases member
      · split at member
        · split at member
          · cases member
          · split at member
            · cases member
            · dsimp only at member
              split at member
              · dsimp only at member
                rcases List.mem_cons.mp member with same | later
                · cases same; exact Nat.le_refl _
                · have bound := protocol_walkChain_position later
                  omega
              · try dsimp only at member
                repeat' (try dsimp only at member; split at member)
                all_goals simp at member
                all_goals cases member; exact Nat.le_refl _
        · repeat' split at member
          all_goals cases member
termination_by l.length
decreasing_by
  all_goals simp [List.length_drop]
  all_goals omega

theorem protocol_walk_position {cfg : Ipv6Config} {b : List UInt8} {e : Ipv6ExtEntry}
    (member : e ∈ (ipv6Walk cfg b).exts) : 40 ≤ e.pos := by
  unfold ipv6Walk at member
  split at member
  · split at member
    · dsimp only at member
      split at member <;> cases member
    · cases member
  · exact protocol_walkChain_position member

theorem valid_fragment_shape {cfg : Ipv6Config} {f : Ipv6Fragment}
    (valid : Ipv6FragmentOf cfg f.wire f) :
    40 ≤ f.perFragment.length ∧ f.nhField < f.perFragment.length := by
  obtain ⟨_, p, e, meaning, member, _, _, _, _, headerPrefix, _, _, field⟩ := valid
  have exts : p.exts = (ipv6Walk cfg f.wire).exts := by
    unfold ipv6Meaning at meaning
    split at meaning
    · split at meaning
      · cases meaning; rfl
      · cases meaning
    · cases meaning
  have position : 40 ≤ e.pos := protocol_walk_position (by rw [← exts]; exact member)
  have lengthWire : f.wire.length = f.perFragment.length + 8 + f.data.length := by
    simp [Ipv6Fragment.wire, FictionetSpec.Ip.natBytes, List.length_append]
    omega
  have prefixLength := congrArg List.length headerPrefix
  simp only [List.length_take] at prefixLength
  have samePosition : e.pos = f.perFragment.length := by omega
  refine ⟨by omega, ?_⟩
  rw [field]
  cases previous : (p.exts.filter (fun h => h.pos < e.pos)).getLast? with
  | none => simp only; omega
  | some h =>
    have hm := List.mem_of_getLast? previous
    have before := (List.mem_filter.mp hm).2
    simp only [decide_eq_true_eq] at before
    simpa only [samePosition] using before

#print axioms protocol_walkChain_position
#print axioms valid_fragment_shape

namespace IncompleteFirst

def fragment : Ipv6Fragment :=
  { arrival := 0, src := 2, dst := 3, ident := 1,
    perFragment := [0x60, 0, 0, 0, 0, 16, 44, 64] ++
      FictionetSpec.Ip.natBytes 16 2 ++ FictionetSpec.Ip.natBytes 16 3,
    nhField := 6, nextHeader := 6, offset := 0, more := true, data := List.replicate 8 0 }

def config : Ipv6Config := FictionetSpec.Ip.RfcExamples.config6

def entry : Ipv6ExtEntry := ⟨40, .fragment 0 true 1, 6⟩

def packet : FictionetSpec.Ip.Ipv6Packet :=
  { header := ⟨0, 0, 16, 44, 64, 2, 3⟩,
    exts := [entry], tail := .fragmentData 48, body := List.replicate 8 0 }

theorem errors (e : FictionetSpec.Ip.Ipv6Error) :
    FictionetSpec.Ip.Ipv6HasError config fragment.wire e ↔ e = .firstFragmentIncomplete := by
  have walked : ipv6Walk config fragment.wire =
      { exts := [entry], soft := [.firstFragmentIncomplete], result := .ok (.fragmentData 48) } :=
    by apply protocolWalk_eq <;> decide +kernel
  have length : fragment.wire.length = 56 := by decide +kernel
  have payload : FictionetSpec.Ip.v6PacketPayloadLength fragment.wire = 16 := by decide +kernel
  have version : FictionetSpec.Ip.v6Version fragment.wire = 6 := by decide +kernel
  cases e <;> simp [FictionetSpec.Ip.Ipv6HasError, walked, length, payload, version]

/-- The pure protocol's fragment validation permits this fragment: the missing
upper-layer header is a permitted rejection, rather than a mandatory one. -/
theorem valid : Ipv6FragmentOf config fragment.wire fragment := by
  constructor
  · rintro ⟨e, has, mandatory⟩
    have same := (errors e).mp has
    subst e
    cases mandatory
  · exact ⟨packet, entry, by decide +kernel⟩

/-- The engine implements the RFC 7112 recommendation to discard it. -/
theorem engine_refuses (cfg : Config) : ¬ Queueable cfg fragment.wire 56 40 := by
  intro queueable
  have required := queueable.2.2.1 (by decide +kernel)
  have absent : headersIncluded cfg fragment.wire 56 40 = false := by rfl
  rw [absent] at required
  cases required

def lastFragment : Ipv6Fragment :=
  { fragment with
    perFragment := [0x60, 0, 0, 0, 0, 20, 44, 64] ++
      FictionetSpec.Ip.natBytes 16 2 ++ FictionetSpec.Ip.natBytes 16 3
    offset := 1
    more := false
    data := List.replicate 12 0 }

def lastPacket : FictionetSpec.Ip.Ipv6Packet :=
  { header := ⟨0, 0, 20, 44, 64, 2, 3⟩,
    exts := [⟨40, .fragment 1 false 1, 6⟩], tail := .fragmentData 48,
    body := List.replicate 12 0 }

theorem last_valid : Ipv6FragmentOf config lastFragment.wire lastFragment := by
  constructor
  · have walked : ipv6Walk config lastFragment.wire =
        { exts := [⟨40, .fragment 1 false 1, 6⟩], soft := [], result := .ok (.fragmentData 48) } :=
      by apply protocolWalk_eq <;> decide +kernel
    have length : lastFragment.wire.length = 60 := by decide +kernel
    have payload : FictionetSpec.Ip.v6PacketPayloadLength lastFragment.wire = 20 := by decide +kernel
    have version : FictionetSpec.Ip.v6Version lastFragment.wire = 6 := by decide +kernel
    rintro ⟨e, has, _⟩
    cases e <;> simp [FictionetSpec.Ip.Ipv6HasError, walked, length, payload, version] at has
  · exact ⟨lastPacket, ⟨40, .fragment 1 false 1, 6⟩, by decide +kernel⟩

def output : List UInt8 :=
  [0x60, 0, 0, 0, 0, 20, 6, 64] ++ FictionetSpec.Ip.natBytes 16 2 ++
    FictionetSpec.Ip.natBytes 16 3 ++ List.replicate 20 0

theorem complete : FictionetSpec.Ip.Ipv6Reassembly false [fragment, lastFragment] output := by
  refine ⟨fragment, lastFragment, by simp, rfl, by simp, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ma b mb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ma mb
    rcases ma with rfl | rfl <;> rcases mb with rfl | rfl <;>
      unfold FictionetSpec.Ip.SameIpv6Packet <;> decide +kernel
  · intro i j a b different ai bj
    have ib : i < 2 := by
      have bound := (List.getElem?_eq_some_iff.mp ai).1
      simpa only [List.length_cons, List.length_nil] using bound
    have jb : j < 2 := by
      have bound := (List.getElem?_eq_some_iff.mp bj).1
      simpa only [List.length_cons, List.length_nil] using bound
    have iv : i = 0 ∨ i = 1 := by omega
    have jv : j = 0 ∨ j = 1 := by omega
    rcases iv with rfl | rfl <;> rcases jv with rfl | rfl
    all_goals first
      | exact False.elim (different rfl)
      | (simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at ai bj
         cases ai; cases bj; unfold FictionetSpec.Ip.Ipv6Overlap; decide +kernel)
  · intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide +kernel
  · intro f member final
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · cases final
    · rfl
  · intro k inside
    change k < 20 at inside
    by_cases early : k < 8
    · exact ⟨fragment, by simp, Nat.zero_le _, early⟩
    · exact ⟨lastFragment, by simp, by change 8 ≤ k; omega, inside⟩
  · intro a ma b mb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ma mb
    rcases ma with rfl | rfl <;> rcases mb with rfl | rfl <;> decide +kernel
  · change FictionetSpec.Ip.EcnReassembly [0, 0] 0
    simp [FictionetSpec.Ip.EcnReassembly]
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    intro f member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide +kernel

theorem required_by_unqualified_minimum :
    (∀ f ∈ [fragment, lastFragment], Ipv6FragmentOf config f.wire f) ∧
    FictionetSpec.Ip.Ipv6Reassembly false [fragment, lastFragment] output ∧
    output.length ≤ FictionetSpec.Ip.ipv6MinReassembly := by
  refine ⟨?_, complete, by decide +kernel⟩
  intro f member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact valid
  · exact last_valid

theorem excluded_by_complete_header_profile :
    ¬ (∀ f ∈ [fragment, lastFragment],
      ¬ FictionetSpec.Ip.Ipv6HasError config f.wire .firstFragmentIncomplete) := by
  intro allowed
  exact allowed fragment (by simp) ((errors _).mpr rfl)

#print axioms valid
#print axioms engine_refuses
#print axioms required_by_unqualified_minimum
#print axioms excluded_by_complete_header_profile

end IncompleteFirst

end IpSpec.Reassembly6
