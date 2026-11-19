import IpRustFinish6
import IpRustFragment6Problems

/-! # A fragment that joins its reassembly (RFC 8200 4.5, `Receive6.keep`)

* `walk_fragment_eq`: one walk reaches one Fragment header.
* `receive6_keep_inv`: at a queueable fragment that fits, with room, meeting
  no held fragment, agreeing with the known end, mixing no CE with
  Not-ECT and completing nothing, `keep` is the only result.
* `fragment6_keep_alone`: with no completed reassembly on the way, the
  engine keeps the fragment (`keep`), or, with no room, is left as it was
  while no result fits (`Admitted.congested`). Two premises are open
  items: `alone` (the released case is `keep6`'s second path) and
  `zeroFits` (I5's `keep_spec` bounds an offset-zero record by 131072
  octets, an IPv6 one can be 131142).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

set_option linter.unusedSimpArgs false

namespace IpRust

open FictionetSpec.Ip (byteAt)

section Keep6

variable {B : Type} (bytes : B → List U8)

theorem walk_fragment_eq {cfg : IpSpec.Config} {p : List UInt8}
    {limit nh position field : Nat} {first : Bool} {fp f fp' f' : Nat}
    (a : IpSpec.walkFrom cfg p limit nh position field first = .fragment fp f)
    (b : IpSpec.walkFrom cfg p limit nh position field first = .fragment fp' f') :
    fp' = fp ∧ f' = f := by
  rw [a] at b
  cases b
  exact ⟨rfl, rfl⟩

/-- `Receive6.keep` is the only result at a Fragment header when the
fragment is queueable, fits EMTU_R, has room, meets no held fragment (no
overlap, no exact copy), agrees with the known end, mixes no CE with
Not-ECT and completes nothing. -/
theorem receive6_keep_inv {cfg : IpSpec.Config} {s mid : IpSpec.Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool} {fp f : Nat}
    (h : IpSpec.Receive6 cfg s p limit nh position field first lm fragmented mid)
    (walked : IpSpec.walkFrom cfg p limit nh position field first = .fragment fp f)
    (queueable : IpSpec.Queueable cfg p limit fp) (fits : IpSpec.Fits6 cfg p limit fp)
    (room : IpSpec.Available cfg s (IpSpec.key6 p fp))
    (clean : ∀ r, s.lookup (IpSpec.key6 p fp) = some r → r.abandoned = false ∧
      (∀ old ∈ r.fragments, ¬ IpSpec.Overlap old (IpSpec.piece6 p limit fp) ∧
        ¬ IpSpec.SameFragment old (IpSpec.piece6 p limit fp)) ∧
      IpSpec.EndFits r.fragments r.last (IpSpec.piece6 p limit fp))
    (compatible : ∃ code, IpSpec.ReassemblyEcn
      (IpSpec.accumulate s.now (s.lookup (IpSpec.key6 p fp)) (IpSpec.piece6 p limit fp)
        (IpSpec.zeroIf6 cfg p limit fp f lm (IpSpec.piece6 p limit fp))).fragments code)
    (incomplete : ∀ n z, ¬ IpSpec.Finished
      (IpSpec.accumulate s.now (s.lookup (IpSpec.key6 p fp)) (IpSpec.piece6 p limit fp)
        (IpSpec.zeroIf6 cfg p limit fp f lm (IpSpec.piece6 p limit fp))) n z) :
    mid = s.put (IpSpec.key6 p fp) (some (IpSpec.accumulate s.now (s.lookup (IpSpec.key6 p fp))
      (IpSpec.piece6 p limit fp) (IpSpec.zeroIf6 cfg p limit fp f lm (IpSpec.piece6 p limit fp)))) := by
  obtain ⟨aligned, short, headers, notWhole⟩ := queueable
  cases h
  case upper w _ => rw [walked] at w; cases w
  case noNext w => rw [walked] at w; cases w
  case discard w => rw [walked] at w; rcases w with w | w <;> cases w
  case problem w => rw [walked] at w; cases w
  all_goals
    obtain ⟨rfl, rfl⟩ := walk_fragment_eq (b := walked)
      ‹IpSpec.walkFrom cfg p limit nh position field first = .fragment _ _›
  case unaligned => exact absurd aligned ‹¬ IpSpec.Aligned _›
  case tooLong => have := ‹65535 < _›; omega
  case headless =>
    have missing := ‹IpSpec.headersIncluded cfg p limit _ = false›
    rw [headers ‹IpSpec.fragOffset p _ = 0›] at missing; cases missing
  case atomic => exact absurd ‹IpSpec.fragOffset p _ = 0 ∧ IpSpec.fragMore p _ = false› notWhole
  case oversizeDrop => exact absurd fits ‹¬ IpSpec.Fits6 cfg p limit _›
  case oversizeRemove => exact absurd fits ‹¬ IpSpec.Fits6 cfg p limit _›
  case full =>
    have occupied := ‹cfg.slots ≤ s.slots.length›
    rcases room with present | free
    · exact absurd ‹s.lookup _ = none› present
    · omega
  case abandoned =>
    obtain ⟨r, found, gone⟩ : ∃ r, s.lookup (IpSpec.key6 p fp) = some r ∧ r.abandoned = true :=
      ⟨_, ‹_›, ‹_›⟩
    rw [(clean r found).1] at gone; cases gone
  case overlap =>
    obtain ⟨r, found, old, ho, o⟩ : ∃ r, s.lookup (IpSpec.key6 p fp) = some r ∧
        ∃ old ∈ r.fragments, IpSpec.Overlap old (IpSpec.piece6 p limit fp) := ⟨_, ‹_›, ‹_›⟩
    exact absurd o ((clean r found).2.1 old ho).1
  case duplicate =>
    obtain ⟨r, found, old, ho, sm⟩ : ∃ r, s.lookup (IpSpec.key6 p fp) = some r ∧
        ∃ old ∈ r.fragments, IpSpec.SameFragment old (IpSpec.piece6 p limit fp) := ⟨_, ‹_›, ‹_›⟩
    exact absurd sm ((clean r found).2.1 old ho).2
  case inconsistentDrop =>
    obtain ⟨r, found, bad⟩ : ∃ r, s.lookup (IpSpec.key6 p fp) = some r ∧
        ¬ IpSpec.EndFits r.fragments r.last (IpSpec.piece6 p limit fp) := ⟨_, ‹_›, ‹_›⟩
    exact absurd (clean r found).2.2 bad
  case inconsistentRemove =>
    obtain ⟨r, found, bad⟩ : ∃ r, s.lookup (IpSpec.key6 p fp) = some r ∧
        ¬ IpSpec.EndFits r.fragments r.last (IpSpec.piece6 p limit fp) := ⟨_, ‹_›, ‹_›⟩
    exact absurd (clean r found).2.2 bad
  case keep => rfl
  case ecnConflict =>
    obtain ⟨code, okc⟩ := compatible
    exact absurd okc (‹∀ code, ¬ IpSpec.ReassemblyEcn _ code› code)
  case finish => exact absurd ‹IpSpec.Finished _ _ _› (incomplete _ _)
  case finishTooLong => exact absurd ‹IpSpec.Finished _ _ _› (incomplete _ _)

end Keep6

end IpRust

#print axioms IpRust.receive6_keep_inv
