import TcpLayer.Lemmas.PeerFirstSyn
import TcpLayer.Lemmas.PeerWsOffered

/-! # Every agreement has one with the option values a host takes

A SYN may have an option more than once, and rfc/tcp lets a receiver use any one of the values (`OptionChoice`;
`AgreedOk` allows each). `agreed_with_taken`: for a host that always takes the value `option` picks, a log
that allows an agreement allows one with the host's values: of the peer's first SYN segment, or no scaling when
one of this side's SYNs has no Window Scale (RFC 7323 section 2.3, "otherwise, it MUST set both
Snd.Wind.Shift and Rcv.Wind.Shift to zero"). -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpTop

theorem agreed_with_taken (option : List Nat → Nat) (among : ∀ v vs, option (v :: vs) ∈ v :: vs)
    {v : IpVersion} {r : Nat} {tr : List Event} {a : Agreed}
    {net : Network} {cfg : LocalConfig} {b : Agreed} (events : ∀ pe ∈ withPrefix tr, EventOk net cfg b pe)
    (allowed : AgreedOk v r tr a) :
    ∃ a', AgreedOk v r tr a' ∧ ∀ syn rest, peerSyns tr = syn :: rest →
      (syn.mssValues ≠ [] → a'.sendMss = flooredMss (option syn.mssValues)) ∧
      (syn.wsValues ≠ [] → a'.sndShift = effectiveShift (option syn.wsValues) ∨
        (a'.sndShift = 0 ∧ (ourSyns tr).any (·.wsValues.isEmpty) = true)) := by
  have inside {vs : List Nat} (some_ : vs ≠ []) : option vs ∈ vs := by
    cases vs with
    | nil => exact absurd rfl some_
    | cons v vs => exact among v vs
  cases syns : peerSyns tr with
  | nil => exact ⟨a, allowed, nofun⟩
  | cons syn rest =>
    -- The send MSS of the first SYN.
    obtain ⟨m, mssOk, mssIs⟩ : ∃ m, (∀ ps, peerSyn tr = some ps → SendMss v ps.seg m) ∧
        (syn.mssValues ≠ [] → m = flooredMss (option syn.mssValues)) := by
      by_cases none_ : syn.mssValues = []
      · exact ⟨a.sendMss, allowed.1, fun some_ => absurd none_ some_⟩
      · refine ⟨_, fun ps first => ?_, fun _ => rfl⟩
        have same := TcpLayerPeerFirstSyn.peerSyns_head events first
        rw [syns, List.head?_cons, Option.some.injEq] at same
        subst same
        obtain ⟨isSyn, -⟩ := allowed.1 ps first
        refine ⟨isSyn, ?_⟩
        cases values : ps.seg.mssValues with
        | nil => exact absurd values none_
        | cons w ws => exact List.mem_map.mpr ⟨_, among w ws, rfl⟩
    by_cases none_ : syn.wsValues = []
    · exact ⟨{ a with sendMss := m }, ⟨mssOk, allowed.2⟩, fun _ _ is => by
        cases is; exact ⟨mssIs, fun some_ => absurd none_ some_⟩⟩
    cases hands : handshakeSeen tr with
    | false =>
      refine ⟨{ a with sendMss := m, sndShift := effectiveShift (option syn.wsValues) },
        ⟨mssOk, fun seen => ?_⟩, fun _ _ is => by cases is; exact ⟨mssIs, fun _ => .inl rfl⟩⟩
      rw [hands] at seen; cases seen
    | true =>
      obtain ⟨scale, stamps⟩ := allowed.2 hands
      have listed : ∃ ps ∈ peerSyns tr, ∃ sc ∈ ps.wsValues,
          effectiveShift (option syn.wsValues) = effectiveShift sc :=
        ⟨syn, by rw [syns]; exact List.mem_cons_self, _, inside none_, rfl⟩
      have offered : (peerSyns tr).any (fun s => !s.wsValues.isEmpty) = true := by
        rw [syns, List.any_cons]; simp [none_]
      have ourSome : ourSyns tr ≠ [] := by
        intro none'; unfold handshakeSeen at hands; simp [none'] at hands
      cases ours : (ourSyns tr).any (fun s => !s.wsValues.isEmpty) with
      | true =>
        -- Both sides offered it: the host's shift with this side's own.
        refine ⟨{ a with sendMss := m, rcvShift := r, sndShift := effectiveShift (option syn.wsValues) },
          ⟨mssOk, fun _ => ⟨?_, stamps⟩⟩, fun _ _ is => by cases is; exact ⟨mssIs, fun _ => .inl rfl⟩⟩
        dsimp only
        split
        · rename_i crossed
          rw [show windowScaleSeen tr = true by unfold windowScaleSeen; rw [ours, offered]; rfl]
          have initial : syn.isInitialSyn = true := by
            obtain ⟨s0, first⟩ := TcpLayerTopPeerWsOffered.peerInitialSyn_of_crossing crossed
            rw [TcpLayerOldSyn.peerSyns_eq, first] at syns
            obtain rfl : s0 = syn := by simpa using congrArg List.head? syns
            unfold peerInitialSyn at first
            obtain ⟨x, found, rfl⟩ := Option.map_eq_some_iff.mp first
            have := List.find?_some found
            simp only [Bool.and_eq_true] at this
            exact this.1
          simp only [↓reduceIte]
          rw [ite_eq_left (by rw [syns, List.any_cons, initial]; simp [none_])]
          exact ⟨by trivial, listed⟩
        · exact .inr ⟨by trivial, listed, ours⟩
      | false =>
        -- This side offered none: both shifts are zero.
        have lacking : (ourSyns tr).any (·.wsValues.isEmpty) = true := by
          cases own : ourSyns tr with
          | nil => exact absurd own ourSome
          | cons s _ =>
            rw [own, List.any_cons, Bool.or_eq_false_iff] at ours
            rw [List.any_cons]; simp only [Bool.not_eq_false'] at ours; rw [ours.1]; rfl
        refine ⟨{ a with sendMss := m, rcvShift := 0, sndShift := 0 },
          ⟨mssOk, fun _ => ⟨?_, stamps⟩⟩, fun _ _ is => by
            cases is; exact ⟨mssIs, fun _ => .inr ⟨rfl, lacking⟩⟩⟩
        dsimp only
        split
        · rw [show windowScaleSeen tr = false by unfold windowScaleSeen; rw [ours]; rfl]
          simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · trivial
          · trivial
        · exact .inl ⟨by trivial, .inr lacking⟩

end TcpTop
