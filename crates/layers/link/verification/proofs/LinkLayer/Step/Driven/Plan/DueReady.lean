import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Inv.State.Invariant
import LinkLayer.Lemmas.Nd.NowRs

/-! # A ready ND frame has its timer due

When Neighbor Discovery has a frame ready at the link's clock (a DAD probe,
a Neighbor Solicitation or a Router Solicitation), its earliest timer
(`next_due`) is not later than that clock: the DAD probe's deadline, the
solicitation's spacing and the Router Solicitation's time are all among the
timers `next_due` takes the earliest of, and each is past when its frame is
ready (`due_le_of_nd_ready`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdWire LinkLayerNdCore

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Router Solicitations are timed as `SolicitAtInv` keeps them: one ready
has its time past. -/
theorem solicit_due_of_inv {s : lm.State} (inv : LinkLayerTop.SolicitAtInv s) (r : rsReadyPred s s.now) :
    s.nd.solicit_at.val ≤ s.now.val := by
  obtain ⟨ne, -, ready⟩ := r
  rcases inv ne with ⟨z, e⟩ | ⟨pos, -, l, hl, e⟩
  · rcases ready with ⟨-, d⟩ | ⟨nz, -⟩
    · rw [e]; unfold activeAt; omega
    · exact absurd z nz
  · rcases ready with ⟨z, -⟩ | ⟨-, m⟩
    · rw [z] at pos; simp at pos
    · rw [hl] at m; simp only at m; rw [e]; unfold activeAt; omega

/-- **A ready ND frame has its timer due.** The Router Solicitation's time
is past when one is ready (`rs`), as the link's relation keeps it. -/
theorem due_le_of_nd_ready {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (rs : rsReadyPred s s.now → s.nd.solicit_at.val ≤ s.now.val)
    {len : Usize} (hlen : discovery.Link.nd_ready_len lm.mem s s.now = ok len) (pos : len > 0#usize)
    {d : U64} (hd : discovery.Link.next_due lm.mem s = ok d) : d.val ≤ s.now.val := by
  have own := inv.own_len_le
  obtain ⟨l, dad, ns, src, r, post⟩ := nd_ready_len_spec s s.now own
  have el : l = len := by have := post.len_run; rw [hlen, ok.injEq] at this; exact this.symm
  subst el
  obtain ⟨d', hd', hdb, -⟩ := LinkLayerNdCore.next_due_spec s own
  have ed : d' = d := by rw [hd, ok.injEq] at hd'; exact hd'.symm
  subst ed
  unfold dueBound at hdb
  dsimp only at hdb
  have notZero : ¬ (dad.val = s.nd.own_len.val ∧ ns.val = s.nd.cache.val.length ∧ r = false) := by
    intro h
    have z := post.len_zero_iff.mpr h
    have : 0 < l.val := pos
    omega
  obtain ⟨dd, dpost⟩ := ready_dad_spec s s.now own
  have edd : dd = dad := by have := dpost.run; rw [post.dad_run, ok.injEq] at this; exact this.symm
  subst edd
  by_cases hdad : dd.val < s.nd.own_len.val
  · obtain ⟨o, ho, tent, -, spaced, passed⟩ := dpost.found hdad
    have dl : d'.val ≤ o.deadline.val := hdb.2.1 dd.val hdad o ho tent
    have facts := inv.own_dad_inv dd.val hdad o ho tent
    have le1 := facts.sent_le
    by_cases sent0 : o.dad.sent.val = 0
    · obtain ⟨-, e⟩ := facts.unsent sent0
      have started := facts.started_le
      have retry : ownRetryAt o s.nd.retrans_ms ≤ s.now.val := by
        unfold ownRetryAt
        cases hr : o.refused with
        | Never => exact Nat.zero_le _
        | At t => exact passed t hr
      have : o.deadline.val ≤ s.now.val := by
        rw [e]; unfold activeAt; omega
      omega
    · have sent1 : o.dad.sent.val = 1 := by omega
      obtain ⟨-, -, e⟩ := facts.sent_once sent1
      have last : o.last.val + s.nd.retrans_ms.val ≤ s.now.val := by
        rcases spaced with z | h
        · omega
        · exact h
      have : o.deadline.val ≤ s.now.val := by
        rw [e]; unfold activeAt; omega
      omega
  · have dle := dpost.le
    have hdad' : dd.val = s.nd.own_len.val := by omega
    obtain ⟨j, sr, npost⟩ := ready_ns_spec s s.now own
    have ej : j = ns := by have := npost.run; rw [post.ns_run, ok.injEq] at this; exact this.symm
    subst ej
    by_cases hns : j.val < s.nd.cache.val.length
    · obtain ⟨source, n, hn, pred⟩ := npost.found hns
      obtain ⟨nz, want, spacedNs⟩ := pred
      have assigned := Library.ok_inj (npost.assigned.symm.trans (assigned_source_eq s.nd own))
      have sends : ¬ awaitsTest s.nd := fun waiting => source (assigned.trans waiting.1)
      have bound := (hdb.2.2.1 n (List.mem_of_getElem? hn) nz).2 want
      have : nsDueAt s.nd n ≤ s.now.val := by
        rw [nsDueAt_sends sends]
        unfold activeAt whenReady
        cases hs : n.ns_spaced_from with
        | Never => simp
        | At t =>
          rw [hs] at spacedNs
          simp only at spacedNs ⊢
          omega
      omega
    · have hns8 : j.val = s.nd.cache.val.length := by have := npost.idx_le; omega
      have rt : r = true := by
        cases r
        · exact absurd ⟨hdad', hns8, rfl⟩ notZero
        · rfl
      obtain ⟨b, hb, iff⟩ := ready_rs_spec s s.now
      have eb : b = r := by have := post.rs_run; rw [hb, ok.injEq] at this; exact this
      subst eb
      have ready := iff.mp rt
      have := rs ready
      have := hdb.1
      omega

end LinkDriven
