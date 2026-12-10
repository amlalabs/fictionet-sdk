import LinkLayer.Lemmas.WakeProgress.Burst
import LinkLayer.Step.Nd.Wire
import LinkLayer.Effect.Advance

/-! # The tentative addresses whose solicitation was not refused at a time

`unrefusedAt t o` is 1 for a tentative address whose last refused
solicitation was not refused at `t`, else 0. Their count (`ownSum`) is at
most 4, and the refusal of the ready solicitation at the link's clock takes
exactly that address out of it and keeps the others (`dad_refused_unrefused`):
a ready address was refused at least `RetransTimer` before the clock, and
`RetransTimer > 0`.

`silentMeasure now s = 5 * linkBurst s + unrefused at the clock a call at
`now` moves the link to`: every `unsent` at one time lowers it (checked
natively on every move, `layers/link/src/no_hangs_tests.rs`,
`silent_measure`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress

set_option autoImplicit false

namespace LinkNoHangs

/-- 1 for a tentative address whose solicitation was not refused at `t`. -/
def unrefusedAt (t : U64) (o : nd.Own) : Nat :=
  match o.state with
  | .Tentative =>
    match o.refused with
    | .At r => if r = t then 0 else 1
    | .Never => 1
  | _ => 0

theorem unrefusedAt_tentOnly (t : U64) : TentOnly (unrefusedAt t) := by
  intro o h
  unfold unrefusedAt
  cases hs : o.state with
  | Tentative => exact absurd hs h
  | Assigned | Duplicate => rfl

theorem unrefusedAt_le (t : U64) (o : nd.Own) : unrefusedAt t o ≤ 1 := by
  unfold unrefusedAt
  split
  · split
    · split <;> omega
    · omega
  · omega

theorem ownSum_unrefused_le (t : U64) (s : ArrayLink) : ownSum (unrefusedAt t) s ≤ 4 := by
  unfold ownSum
  have own4 : s.nd.own.val.length = 4 := s.nd.own.property
  have take4 : (s.nd.own.val.take s.nd.own_len.val).length ≤ 4 := by
    rw [List.length_take, own4]; omega
  have h : ∀ l : List nd.Own, (l.map (unrefusedAt t)).sum ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := unrefusedAt_le t x
      omega
  exact (h _).trans take4

/-- The measure every `unsent` at one time lowers. -/
def silentMeasure (now : U64) (s : ArrayLink) : Nat :=
  5 * linkBurst s + ownSum (unrefusedAt (LinkEffect.advancedNow s.now now)) s

/-- **A refusal of the ready DAD solicitation at the link's clock takes that
address out of the unrefused count**, keeps the other addresses, and leaves
the clock. -/
theorem dad_refused_unrefused {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (idx : Usize)
    (hidx : idx.val < s.nd.own_len.val) (o : nd.Own)
    (ho : s.nd.own.val[idx.val]? = some o) (hst : o.state = .Tentative)
    (hsent : o.dad.sent.val < s.nd.dad_transmits.val)
    (hpass : LinkLayerNdWire.dadRefusedPassed s.nd.retrans_ms s.now o) {s' : ArrayLink}
    (hrun : discovery.Link.dad_refused Mem s s.now idx = ok s') :
    ownSum (unrefusedAt s.now) s' + 1 = ownSum (unrefusedAt s.now) s ∧ s'.now = s.now := by
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  obtain ⟨s1, post⟩ := LinkLayerNdWire.dad_refused_spec inv idx hidx o ho hst hsent hpass m hm
  rw [post.run, ok.injEq] at hrun
  subst hrun
  obtain ⟨dl, hown1⟩ := post.own_set
  have hs1 := post.frame
  have hle4 := inv.own_len_le
  have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hlen1 : s1.nd.own_len = s.nd.own_len := by rw [hs1]
  let o' : nd.Own := { o with deadline := dl, refused := .At s.now }
  have htake : s1.nd.own.val.take s1.nd.own_len.val =
      (s.nd.own.val.take s.nd.own_len.val).set idx.val o' := by
    rw [hlen1, hown1, List.take_set]
  have hti : idx.val < (s.nd.own.val.take s.nd.own_len.val).length := by
    rw [List.length_take]; omega
  have hL : (s.nd.own.val.take s.nd.own_len.val)[idx.val]'hti = o :=
    Option.some.inj ((List.getElem?_eq_getElem hti).symm.trans
      (by rw [List.getElem?_take_of_lt hidx]; exact ho))
  have hsum := sum_map_set_add (unrefusedAt s.now)
    (s.nd.own.val.take s.nd.own_len.val) idx.val o' hti
  rw [hL] at hsum
  have hw' : unrefusedAt s.now o' = 0 := by
    simp [unrefusedAt, o', hst]
  have hrpos : 0 < s.nd.retrans_ms.val := inv.retrans_bounds.1
  have hw : unrefusedAt s.now o = 1 := by
    unfold unrefusedAt
    simp only [hst]
    cases hr : o.refused with
    | Never => rfl
    | At t =>
      have := hpass t hr
      have hne : t ≠ s.now := by
        intro e; subst e; omega
      simp [hne]
  refine ⟨?_, by rw [hs1]⟩
  unfold ownSum
  rw [htake]
  omega

#print axioms dad_refused_unrefused

end LinkNoHangs
