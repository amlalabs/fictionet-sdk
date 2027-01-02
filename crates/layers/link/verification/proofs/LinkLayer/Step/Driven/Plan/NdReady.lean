import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Bridge.Base.TimersNoop
import LinkLayer.Effect.Constants

/-! # The ND frame ready reads only Neighbor Discovery's state

`discovery::Link::nd_ready_len` answers the length of the DAD probe,
Neighbor Solicitation or Router Solicitation ready at `now`. It reads the
own addresses, the Router Solicitation fields and which Neighbor Cache rows
hold a ready solicitation (`nd_ready_len_congr'`). So the ARP failure pass
and the owed-up pops a `pull` runs leave the answer as it was
(`nd_ready_len_congr`), and so does a quiet pass of the timers, which only
empties failed rows, none holding a solicitation (`nd_ready_len_quiet`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdWire LinkLayerNdBridge

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

theorem ready_dad_congr {s s' : lm.State} (nd : s'.nd = s.nd) (now : U64) :
    discovery.Link.ready_dad lm.mem s' now = discovery.Link.ready_dad lm.mem s now := by
  unfold discovery.Link.ready_dad
  rw [nd]

theorem ready_rs_congr {s s' : lm.State} (nd : s'.nd = s.nd) (now : U64) :
    discovery.Link.ready_rs lm.mem s' now = discovery.Link.ready_rs lm.mem s now := by
  unfold discovery.Link.ready_rs
  rw [nd]

/-- Whether a solicitation is ready reads only the source address and which
rows hold a ready one. -/
theorem ns_ready_congr' {s s' : lm.State} (own : s.nd.own_len.val ≤ 4)
    (own' : s'.nd.own_len.val ≤ 4) {now : U64}
    (src : nd.Nd.assigned_source lm.mem s'.nd = nd.Nd.assigned_source lm.mem s.nd)
    (ready : (∃ j < s'.nd.cache.val.length, ∃ n, s'.nd.cache.val[j]? = some n ∧ nsReadyPred s' now n) ↔
      (∃ j < s.nd.cache.val.length, ∃ n, s.nd.cache.val[j]? = some n ∧ nsReadyPred s now n))
    {i i' : Usize} (h : discovery.Link.ready_ns lm.mem s now = ok i)
    (h' : discovery.Link.ready_ns lm.mem s' now = ok i') :
    i'.val < s'.nd.cache.val.length ↔ i.val < s.nd.cache.val.length := by
  obtain ⟨j, sr, post⟩ := ready_ns_spec s now own
  obtain ⟨j', sr', post'⟩ := ready_ns_spec s' now own'
  have ej : j = i := by have := post.run; rw [h, ok.injEq] at this; exact this.symm
  have ej' : j' = i' := by have := post'.run; rw [h', ok.injEq] at this; exact this.symm
  subst ej ej'
  have esrc : sr' = sr := by
    have a := post'.assigned
    rw [src, post.assigned, ok.injEq] at a
    exact a.symm
  subst esrc
  have b := post.idx_le
  have b' := post'.idx_le
  constructor
  · intro lt'
    obtain ⟨ne, n, hn, hp⟩ := post'.found lt'
    obtain ⟨k, hk, m, hm, hpm⟩ := ready.mp ⟨j'.val, lt', n, hn, hp⟩
    by_contra ge
    rcases post.none (by omega) with z | none
    · exact ne z
    · exact none k hk m hm hpm
  · intro lt
    obtain ⟨ne, n, hn, hp⟩ := post.found lt
    obtain ⟨k, hk, m, hm, hpm⟩ := ready.mpr ⟨j.val, lt, n, hn, hp⟩
    by_contra ge
    rcases post'.none (by omega) with z | none
    · exact ne z
    · exact none k hk m hm hpm

/-- **`nd_ready_len` reads the DAD probe, Router Solicitation and source
address that are ready, and whether a row holds a ready solicitation.** -/
theorem nd_ready_len_congr' {s s' : lm.State} (own : s.nd.own_len.val ≤ 4)
    (own' : s'.nd.own_len.val ≤ 4) {now : U64}
    (dad : discovery.Link.ready_dad lm.mem s' now = discovery.Link.ready_dad lm.mem s now)
    (rs : discovery.Link.ready_rs lm.mem s' now = discovery.Link.ready_rs lm.mem s now)
    (src : nd.Nd.assigned_source lm.mem s'.nd = nd.Nd.assigned_source lm.mem s.nd)
    (ownLen : s'.nd.own_len = s.nd.own_len) (owns : s'.nd.own = s.nd.own)
    (ready : (∃ j < s'.nd.cache.val.length, ∃ n, s'.nd.cache.val[j]? = some n ∧ nsReadyPred s' now n) ↔
      (∃ j < s.nd.cache.val.length, ∃ n, s.nd.cache.val[j]? = some n ∧ nsReadyPred s now n))
    {len : Usize} (h : discovery.Link.nd_ready_len lm.mem s now = ok len) :
    discovery.Link.nd_ready_len lm.mem s' now = ok len := by
  obtain ⟨l, d, ns, sr, r, post⟩ := nd_ready_len_spec s now own
  obtain ⟨l', d', ns', sr', r', post'⟩ := nd_ready_len_spec s' now own'
  have el : l = len := by have := post.len_run; rw [h, ok.injEq] at this; exact this.symm
  subst el
  have edad : d' = d := by
    have a := post'.dad_run
    rw [dad, post.dad_run, ok.injEq] at a
    exact a.symm
  have esrc : sr' = sr := by
    have a := post'.assigned
    rw [src, post.assigned, ok.injEq] at a
    exact a.symm
  have ers : r' = r := by
    have a := post'.rs_run
    rw [rs, post.rs_run, ok.injEq] at a
    exact a.symm
  subst edad esrc ers
  have ens := ns_ready_congr' own own' src ready post.ns_run post'.ns_run
  rw [post'.len_run]
  congr 1
  apply UScalar.eq_of_val_eq
  have dle : d'.val ≤ s.nd.own_len.val := by
    obtain ⟨d0, dpost⟩ := ready_dad_spec s now own
    have := dpost.run
    rw [post.dad_run, ok.injEq] at this
    rw [this]; exact dpost.le
  have nle : ns.val ≤ s.nd.cache.val.length := by
    obtain ⟨j, sr0, npost⟩ := ready_ns_spec s now own
    have := npost.run
    rw [post.ns_run, ok.injEq] at this
    rw [this]; exact npost.idx_le
  have nle' : ns'.val ≤ s'.nd.cache.val.length := by
    obtain ⟨j, sr0, npost⟩ := ready_ns_spec s' now own'
    have := npost.run
    rw [post'.ns_run, ok.injEq] at this
    rw [this]; exact npost.idx_le
  by_cases hd : d'.val < s.nd.own_len.val
  · have size : s.nd.own.val.length = 4 := s.nd.own.property
    obtain ⟨o, ho⟩ : ∃ o, s.nd.own.val[d'.val]? = some o :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [post.len_dad hd o ho,
      post'.len_dad (by rw [ownLen]; exact hd) o (by rw [owns]; exact ho)]
  · have hd' : d'.val = s.nd.own_len.val := by omega
    have hd'' : d'.val = s'.nd.own_len.val := by rw [ownLen]; exact hd'
    by_cases hn : ns.val < s.nd.cache.val.length
    · rw [post.len_ns hd' hn, post'.len_ns hd'' (ens.mpr hn)]
    · have hn8 : ns.val = s.nd.cache.val.length := by omega
      have hn8' : ns'.val = s'.nd.cache.val.length := by have := fun h => hn (ens.mp h); omega
      cases r'
      · rw [post.len_idle hd' hn8 rfl, post'.len_idle hd'' hn8' rfl]
      · rw [post.len_rs hd' hn8 rfl, post'.len_rs hd'' hn8' rfl]

/-- **`nd_ready_len` reads only Neighbor Discovery's state.** -/
theorem nd_ready_len_congr {s s' : lm.State} (nd : s'.nd = s.nd) (own : s.nd.own_len.val ≤ 4)
    {now : U64} {len : Usize} (h : discovery.Link.nd_ready_len lm.mem s now = ok len) :
    discovery.Link.nd_ready_len lm.mem s' now = ok len := by
  have pred : ∀ n, nsReadyPred s' now n ↔ nsReadyPred s now n := by
    intro n; unfold nsReadyPred; rw [nd]
  refine nd_ready_len_congr' own (by rw [nd]; exact own) (ready_dad_congr nd now)
    (ready_rs_congr nd now) (by rw [nd]) (by rw [nd]) (by rw [nd]) ?_ h
  rw [nd]
  exact exists_congr fun j => and_congr_right fun _ => exists_congr fun n =>
    and_congr_right fun _ => pred n

/-- Reporting the default router does not change the frame ready to send. -/
theorem nd_ready_len_told {s s' : lm.State}
    (frame : s'.nd = { s.nd with router_told := s'.nd.router_told }) (own : s.nd.own_len.val ≤ 4)
    {now : U64} {len : Usize} (h : discovery.Link.nd_ready_len lm.mem s now = ok len) :
    discovery.Link.nd_ready_len lm.mem s' now = ok len := by
  refine nd_ready_len_congr' own (by rw [frame]; exact own) ?_ ?_ ?_
    (by rw [frame]) (by rw [frame]) ?_ h
  · unfold discovery.Link.ready_dad
    rw [LinkLayerNdCore.owned_same lm.mem (n := s.nd) (by rw [frame]) (by rw [frame]), frame]
  · unfold discovery.Link.ready_rs
    rw [frame]
  · exact LinkLayerNdCore.assigned_source_same lm.mem (by rw [frame]) (by rw [frame])
  · unfold nsReadyPred
    rw [frame]

/-- The address tests ready read neither the Neighbor Cache nor its count of solicitations. -/
theorem ready_dad_quiet {s z : lm.State} (frame : z.nd = { s.nd with cache := z.nd.cache, ns_unheld := z.nd.ns_unheld })
    (now : U64) : discovery.Link.ready_dad lm.mem z now = discovery.Link.ready_dad lm.mem s now := by
  unfold discovery.Link.ready_dad nd.Nd.owned; rw [frame]

/-- **A quiet pass of the timers leaves `nd_ready_len` as it was**: it only
empties failed rows, and a failed row holds no solicitation. -/
theorem nd_ready_len_quiet {c : _root_.Link.Calls.Config} {s z : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (frame : z.nd = { s.nd with cache := z.nd.cache, ns_unheld := z.nd.ns_unheld })
    (size : z.nd.cache.val.length = s.nd.cache.val.length) (rows : ∀ j < s.nd.cache.val.length, QuietRow s z j)
    {now : U64} {len : Usize} (h : discovery.Link.nd_ready_len lm.mem s now = ok len) :
    discovery.Link.nd_ready_len lm.mem z now = ok len := by
  have own := inv.own_len_le
  have pred : ∀ n, nsReadyPred z now n ↔ nsReadyPred s now n := by
    intro n; unfold nsReadyPred; rw [frame]
  have rs : discovery.Link.ready_rs lm.mem z now = discovery.Link.ready_rs lm.mem s now := by
    unfold discovery.Link.ready_rs; rw [frame]
  have src : nd.Nd.assigned_source lm.mem z.nd = nd.Nd.assigned_source lm.mem s.nd := by
    unfold nd.Nd.assigned_source nd.Nd.owned; rw [frame]
  refine nd_ready_len_congr' own (by rw [frame]; exact own) (ready_dad_quiet frame now) rs src (by rw [frame])
    (by rw [frame]) ?_ h
  rw [size]
  constructor
  · rintro ⟨j, hj, n, hn, hp⟩
    refine ⟨j, hj, n, ?_, (pred n).mp hp⟩
    rcases rows j hj with ⟨e, -⟩ | ⟨m, -, -, -, cleared⟩
    · rw [← e]; exact hn
    · rw [cleared, Option.some.injEq] at hn
      subst hn
      exact (hp.1 (by simp [LinkEffect.no_neighbour6_eq])).elim
  · rintro ⟨j, hj, n, hn, hp⟩
    refine ⟨j, hj, n, ?_, (pred n).mpr hp⟩
    rcases rows j hj with ⟨e, -⟩ | ⟨m, hm, failed, -, -⟩
    · rw [e]; exact hn
    · rw [hn, Option.some.injEq] at hm
      subst hm
      have none := (inv.cache_failed n (List.mem_of_getElem? hn) hp.1 failed).2.1
      exact absurd none hp.2.1

end LinkDriven
