import DnsEngine.Lemmas.Responder.Lookup.Returns.Staging
import DnsEngine.Lemmas.Responder.Lookup.Returns.Wildcard

/-! # The answer for a name that does not exist returns

`absent` looks at each ancestor of the name once. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt
open DnsResponderLookupNegative (NameIs)
open DnsEffect.Responder.Resolve (Absent.Walk Closest.Staged starLabel absent_effect closest_effect nxdomain_effect)

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
variable {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {z at_ length : Usize}

theorem nxdomain_returns (hlaw : DnsResponderArena.MemoryLawful MI) (inv : Inv MI config held .Answer s rp) (inUse : z.val < s.zones_len.val)
    (named : NameIn MI s rp at_ length) (ask : responder.Ask) :
    ∃ r s' rp', responder.resolve.Server.nxdomain MI s rp z at_ length ask = ok (r, s', rp') := by
  obtain ⟨_, _, view, here, -⟩ := named_here hlaw named
  obtain ⟨blocked, isBlocked⟩ := is_blocked_returns hlaw inv.good here
  cases blocked with
  | true =>
    obtain ⟨_, _, _, negative⟩ := negative_returns hlaw (inv.head rp.rcode rp.aa true) (by simp [rank]) inUse responder.write.NXDOMAIN
    exact ⟨_, _, _, (nxdomain_effect ..).mpr (.blocked view isBlocked negative)⟩
  | false =>
  cases ask with
  | Missing => exact ⟨_, _, _, (nxdomain_effect ..).mpr (.missing view isBlocked rfl)⟩
  | Never =>
    obtain ⟨_, _, _, negative⟩ := negative_returns hlaw inv (by simp [rank]) inUse responder.write.NXDOMAIN
    exact ⟨_, _, _, (nxdomain_effect ..).mpr (.negative view isBlocked rfl negative)⟩

/-- `closest` stages `*` and the ancestor's name, or finds no room for them. -/
private theorem star_returns (hlaw : DnsResponderArena.MemoryLawful MI) (inv : Inv MI config held .Answer s rp) {st : Slice U8}
    (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) {ancestor : Usize} {n : Dns.Name}
    (here : NameHere st ancestor n) (inside : ancestor.val + n.flat.length ≤ rp.staged.val) :
    ∃ staged s' rp', Closest.Staged MI s rp ancestor staged s' rp' := by
  obtain ⟨end_, nameEnd, isEnd⟩ := DnsResponderStore.name_end_flat st n ancestor here.valid.1 here.at_ (by scalar_tac)
  obtain ⟨rest, isRest⟩ := DnsNameWire.usize_at n.flat.length (by scalar_tac)
  have ends : end_.val = rest.val + ancestor.val := by rw [isEnd, isRest, Nat.add_comm]
  obtain ⟨_, rows⟩ := inv.rows
  obtain ⟨_, _, at_⟩ := rows.built
  have same := at_.stage_ref
  rw [view, ok.injEq] at same; subst same
  obtain ⟨_, _, _, stage⟩ := stage_returns hlaw s rp starLabel 0#usize 2#usize
  cases stage_staged MI hlaw s rp _ _ _ st view at_.staged_le stage with
  | refused => exact ⟨_, _, _, .starFull view nameEnd ends stage⟩
  | @copied stage' _ staged' view' same _ fits grown =>
    obtain ⟨again, _, _, copy⟩ := stage_again_returns hlaw { s with arenas := { s.arenas with stage := stage' } } { rp with staged := staged' }
      (from_ := ancestor) rest (by dsimp only; omega) (fun st' view => by
        rw [view', ok.injEq] at view; subst view; dsimp only; omega)
    cases again with
    | none => exact ⟨_, _, _, .ancestorFull view nameEnd ends stage copy⟩
    | some => exact ⟨_, _, _, .staged view nameEnd ends stage copy⟩

/-- `closest` returns for the ancestor of a staged name that `k` labels are above. -/
private theorem closest_returns (hlaw : DnsResponderArena.MemoryLawful MI) (inv : Inv MI config held .Answer s rp) (inUse : z.val < s.zones_len.val)
    {n : Dns.Name} (named : NameIs MI s rp at_ length n) {st : Slice U8}
    (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) {k ancestor : Usize} (up : 0 < k.val) (few : k.val ≤ n.length)
    (skip : zones.skip st at_ k = ok ancestor) (ask : responder.Ask) :
    ∃ r s' rp', responder.resolve.Server.closest MI s rp z (at_, length) ancestor ask = ok (r, s', rp') := by
  obtain ⟨_, _, _, _, _, inside⟩ := named_here hlaw ⟨n, named⟩
  have here : NameHere st at_ n := .staged named.1 (named.2.2 st view)
  obtain ⟨after, starts⟩ := here.starts
  obtain ⟨_, skipped, ancestorStarts⟩ := skip_spec st at_ k n after few here.valid.1 starts
  obtain ⟨_, skipped', ancestorHere, ends⟩ := skip_returns here few
  rw [skip, ok.injEq] at skipped skipped'
  subst skipped skipped'
  obtain ⟨staged, s2, rp2, run⟩ := star_returns hlaw inv view ancestorHere (by have := named.2.1; omega)
  cases staged with
  | false => exact ⟨_, _, _, (closest_effect ..).mpr (.full run)⟩
  | true =>
  obtain ⟨_, rows⟩ := inv.rows
  have star := DnsResponderLookupAbsent.closest_staged MI hlaw (.ofRows inv.good inv.data ⟨rows.built, rows.allFrom, rows.isOpen, rfl⟩)
    at_ length n named k.val up few st view after starts ancestor ancestorStarts run
  have kept := DnsResponderLookupBuilt.closest_staged MI hlaw inv inUse ⟨n, named⟩ run
  have valid := (DnsResponderLookupAbsent.valid_star named.1 up few).1
  obtain ⟨_, view'⟩ := ref_ok hlaw.stage s2.arenas.stage
  obtain ⟨wild, isWild⟩ := name_exists_returns hlaw kept.inv.good z (.staged valid (star.star _ view'))
  cases wild with
  | true =>
    obtain ⟨_, _, _, wildcard⟩ := wildcard_returns hlaw kept.inv kept.zone star.named valid star.star
    exact ⟨_, _, _, (closest_effect ..).mpr (.wildcard run view' isWild wildcard)⟩
  | false =>
    obtain ⟨_, _, _, nxdomain⟩ := nxdomain_returns hlaw kept.back_inv kept.zone kept.back_named ask
    exact ⟨_, _, _, (closest_effect ..).mpr (.nxdomain run view' isWild (by rw [kept.back]; exact nxdomain))⟩

theorem absent_returns (hlaw : DnsResponderArena.MemoryLawful MI) (inv : Inv MI config held .Answer s rp) (inUse : z.val < s.zones_len.val)
    (named : NameIn MI s rp at_ length) (ask : responder.Ask) :
    ∃ r s' rp', responder.resolve.Server.absent MI s rp z at_ length ask = ok (r, s', rp') := by
  obtain ⟨n, staged⟩ := id named
  obtain ⟨st, view⟩ := ref_ok hlaw.stage s.arenas.stage
  have here : NameHere st at_ n := .staged staged.1 (staged.2.2 st view)
  obtain ⟨labels, count, isLabels⟩ := labels_returns here
  have ⟨_, _, _, walk⟩ := DnsEffect.Lib.climb (n := labels.val + 1)
    (motive := fun k => 0 < k.val → ∃ r s' rp', Absent.Walk MI s rp z at_ length ask st labels k r s' rp') (by
      have most := Dns.Work.name_length_le_wireLength n
      have := staged.1.2
      scalar_tac)
    (fun _ past _ => by
      obtain ⟨_, _, _, nxdomain⟩ := nxdomain_returns hlaw inv inUse named ask
      exact ⟨_, _, _, .none past nxdomain⟩)
    (fun k next lt succ rest up => by
      obtain ⟨_, skip, ancestor, -⟩ := skip_returns here (k := k) (by omega)
      obtain ⟨found, exists_⟩ := name_exists_returns hlaw inv.good z ancestor
      cases found with
      | false =>
        obtain ⟨_, _, _, walk⟩ := rest (by omega)
        exact ⟨_, _, _, .up (by omega) skip exists_ succ walk⟩
      | true =>
        obtain ⟨_, _, _, closest⟩ := closest_returns hlaw inv inUse staged view up (by omega) skip ask
        exact ⟨_, _, _, .closest (by omega) skip exists_ closest⟩) 1#usize (by simp)
  exact ⟨_, _, _, (absent_effect ..).mpr (.mk view count walk)⟩

end DnsResponderLookupReturns
